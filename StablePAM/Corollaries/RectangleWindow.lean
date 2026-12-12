import StablePAM.Windows.NonlinearWindowRemainder
import StablePAM.Windows.WindowCutoffRemoval

/-! The actual normalized averages and sharp and heat amplitudes for rectangular windows. -/
open MeasureTheory ProbabilityTheory Set Function Filter ENNReal
namespace StablePAM.SectionFour
open WindowFubini
variable {d : ℕ} (l u : Fin d → ℝ) {R t α : ℝ}

def scaledRectangle (R : ℝ) := Icc (fun i => R*l i) (fun i => R*u i)
noncomputable def rectangleMeasure (R : ℝ) : Measure (Fin d → ℝ) := volume.restrict (scaledRectangle l u R)
instance (R : ℝ) : IsFiniteMeasure (rectangleMeasure l u R) where
  measure_univ_lt_top := by rw [rectangleMeasure, Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top

noncomputable def rectangleVolume := ∏ i, (u i - l i)
noncomputable def rectangleSharpAmplitude (α R t : ℝ) : SpaceTime d → ℝ :=
  ((Ioo 0 t) ×ˢ scaledRectangle l u R).indicator (fun _ => R^(-(d:ℝ)/α))
noncomputable def rectangleHeatAmplitude (α R t : ℝ) (q : SpaceTime d) : ℝ :=
  if q.1 ∈ Ioo 0 t then R^(-(d:ℝ)/α) * (phi (rectangleMeasure l u R) t q.1 q.2).toReal else 0
noncomputable def rectangleFullAverage (α β R t : ℝ) (n : Measure (WindowAtom d)) : ℝ :=
  R^(-(d:ℝ)/α)/β * ∫ x, uStar α β n (t,x)-1 ∂rectangleMeasure l u R
noncomputable def rectangleCutoffAverage (α β a b R t : ℝ) (n : Measure (WindowAtom d)) : ℝ :=
  R^(-(d:ℝ)/α)/β * ∫ x, (cutoffSol α β a b n (t,x)).toReal-1 ∂rectangleMeasure l u R

theorem measurable_rectangleSharpAmplitude : Measurable (rectangleSharpAmplitude l u α R t) :=
  measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Icc)
theorem measurable_rectangleHeatAmplitude : Measurable (rectangleHeatAmplitude l u α R t) :=
  Measurable.ite (measurable_fst measurableSet_Ioo) (measurable_const.mul (phi_meas _ _).ennreal_toReal) measurable_const
theorem rectangleVolume_nonneg (h : l ≤ u) : 0 ≤ rectangleVolume l u :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h i)
theorem volume_scaledRectangle (h : l ≤ u) (hR : 0 ≤ R) :
    volume (scaledRectangle l u R) = ENNReal.ofReal (R^d * rectangleVolume l u) := by
  simp only [scaledRectangle,Real.volume_Icc_pi,←mul_sub,ENNReal.ofReal_mul hR,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow hR,
    ←ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (h i)),←ENNReal.ofReal_mul (pow_nonneg hR _),rectangleVolume]

theorem rectangle_phi_le_one (hs : s < t) (y : Fin d → ℝ) : phi (rectangleMeasure l u R) t s y ≤ 1 := by
  unfold phi rectangleMeasure
  apply (setLIntegral_le_lintegral _ _).trans_eq
  simpa only [heat_comm (t-s) _ y] using heat_lintegral_eq_one (sub_pos.mpr hs) y

theorem rectangle_phi_mass (hs : s < t) : (∫⁻ y, phi (rectangleMeasure l u R) t s y) = volume (scaledRectangle l u R) := by
  have hm := (measurable_heat (d := d)).comp (by fun_prop :
    Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => (t-s,z.2,z.1)))
  unfold phi
  rw [lintegral_lintegral_swap (f := fun y x => heat (t-s) x y) hm.aemeasurable]
  simp [heat_lintegral_eq_one (sub_pos.mpr hs),rectangleMeasure]

theorem rectangleHeatAmplitude_nonneg (hR : 0 ≤ R) (q : SpaceTime d) : 0 ≤ rectangleHeatAmplitude l u α R t q := by
  unfold rectangleHeatAmplitude; split_ifs <;> positivity

theorem rectangleSharpAmplitude_nonneg (hR : 0 ≤ R) (q : SpaceTime d) : 0 ≤ rectangleSharpAmplitude l u α R t q :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg hR _) _

theorem rectangleHeat_moment {p : ℝ} (hl : l ≤ u) (hR : 0 < R) (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (∫⁻ q, ENNReal.ofReal ((rectangleHeatAmplitude l u α R t q)^p)) ≤
      ENNReal.ofReal ((R^(-(d:ℝ)/α))^p * (R^d * rectangleVolume l u) * t) := by
  let k := R^(-(d:ℝ)/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hV := rectangleVolume_nonneg l u hl
  have hm := ((measurable_rectangleHeatAmplitude (α := α) (R := R) (t := t) l u).pow_const p).ennreal_ofReal
  change (∫⁻ q, ENNReal.ofReal (rectangleHeatAmplitude l u α R t q ^p) ∂((volume : Measure ℝ).prod volume)) ≤ _
  rw [lintegral_prod _ hm.aemeasurable]
  apply (lintegral_mono (g := (Ioo 0 t).indicator (fun _ => ENNReal.ofReal (k^p * (R^d * rectangleVolume l u)))) ?_).trans_eq
  · rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,sub_zero,← ENNReal.ofReal_mul (by positivity)]
  · intro s
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]
      let H := phi (rectangleMeasure l u R) t s
      have e (y) : ENNReal.ofReal (rectangleHeatAmplitude l u α R t (s,y)^p) ≤ ENNReal.ofReal (k^p)*H y := by
        have H1 : H y ≤ 1 := rectangle_phi_le_one l u hs.2 y
        have H2 : H y ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top H1
        simp only [rectangleHeatAmplitude,ite_eq_left hs]
        rw [Real.mul_rpow hk ENNReal.toReal_nonneg,ENNReal.ofReal_mul (Real.rpow_nonneg hk _)]
        apply mul_le_mul' le_rfl
        exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one ENNReal.toReal_nonneg
          ((ENNReal.toReal_mono ENNReal.one_ne_top H1).trans_eq ENNReal.toReal_one) hp)).trans_eq (ENNReal.ofReal_toReal H2)
      apply (lintegral_mono e).trans_eq
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,show (∫⁻ y, H y) = _ from rectangle_phi_mass l u hs.2,
        volume_scaledRectangle l u hl hR.le,← ENNReal.ofReal_mul (Real.rpow_nonneg hk _)]
    · simp [rectangleHeatAmplitude,hs,show ¬(0<s ∧ s<t) from hs,Real.zero_rpow (zero_lt_one.trans_le hp).ne']

theorem integrable_rectangleHeat (hl : l ≤ u) (hR : 0 < R) (ht : 0 ≤ t) : Integrable (rectangleHeatAmplitude l u α R t) := by
  refine ⟨(measurable_rectangleHeatAmplitude l u).aestronglyMeasurable,?_⟩
  have h := rectangleHeat_moment (α := α) l u hl hR ht (le_refl (1:ℝ))
  simpa only [Real.rpow_one,hasFiniteIntegral_iff_enorm,Real.eNorm_eq_ofReal (rectangleHeatAmplitude_nonneg l u hR.le _)] using h.trans_lt ENNReal.ofReal_lt_top

theorem rectangleHeat_alpha (hl : l ≤ u) (hR : 0 < R) (ht : 0 ≤ t) (hα : 1 ≤ α) :
    (∫⁻ q, ENNReal.ofReal ((rectangleHeatAmplitude l u α R t q)^α)) ≤ ENNReal.ofReal (rectangleVolume l u*t) := by
  have h := rectangleHeat_moment l u hl hR ht hα (α := α)
  rwa [←Real.rpow_mul hR.le,div_mul_cancel₀ _ (zero_lt_one.trans_le hα).ne',Real.rpow_neg hR.le,Real.rpow_natCast,
    ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hR.ne'),one_mul] at h

theorem rectangleSharp_integral {p : ℝ} (hl : l ≤ u) (hR : 0 < R) (ht : 0 ≤ t) (hp : 0 < p) :
    (∫⁻ q, ENNReal.ofReal ((rectangleSharpAmplitude l u α R t q)^p)) =
      ENNReal.ofReal ((R^(-(d:ℝ)/α))^p * (R^d * rectangleVolume l u) * t) := by
  let S := (Ioo 0 t) ×ˢ scaledRectangle l u R
  have e : (fun q => ENNReal.ofReal (rectangleSharpAmplitude l u α R t q ^p)) =
      S.indicator fun _ => ENNReal.ofReal ((R^(-(d:ℝ)/α))^p) := by
    ext q
    change ENNReal.ofReal ((S.indicator (fun _ => _) q)^p) = S.indicator _ q
    by_cases h : q ∈ S
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]
  rw [e]
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Icc
  rw [show (lintegral volume (S.indicator (fun _ => ENNReal.ofReal ((R^(-(d:ℝ)/α))^p)))) = _ from lintegral_indicator_const hS _]
  change ENNReal.ofReal _ * ((volume : Measure ℝ).prod volume) ((Ioo 0 t) ×ˢ scaledRectangle l u R) = _
  rw [Measure.prod_prod,Real.volume_Ioo,sub_zero,volume_scaledRectangle l u hl hR.le]
  have hV := rectangleVolume_nonneg l u hl
  rw [←ENNReal.ofReal_mul ht,←ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hR.le _) _)]
  congr 1; ring

theorem integrable_rectangleSharp_rpow {p : ℝ} (hl : l ≤ u) (hR : 0 < R) (ht : 0 ≤ t) (hp : 0 < p) :
    Integrable (fun q => rectangleSharpAmplitude l u α R t q^p) := by
  refine ⟨((measurable_rectangleSharpAmplitude l u).pow_const p).aestronglyMeasurable,?_⟩
  have h := rectangleSharp_integral (α := α) l u hl hR ht hp
  simpa only [hasFiniteIntegral_iff_enorm,Real.eNorm_eq_ofReal (Real.rpow_nonneg (rectangleSharpAmplitude_nonneg l u hR.le _) _)] using h.trans_lt ENNReal.ofReal_lt_top

end StablePAM.SectionFour
