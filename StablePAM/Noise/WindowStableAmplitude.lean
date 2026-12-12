import StablePAM.Windows.WindowKernelNorm
import StablePAM.Noise.DeterministicMarks

/-! Deterministic amplitudes whose stable integrals give the heat-window and sharp-box laws. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM.SectionFour
open WindowFubini
variable {d : ℕ} {α R t : ℝ}

noncomputable def heatStableAmplitude (d : ℕ) (α R t : ℝ) (q : SpaceTime d) :=
  if q.1 ∈ Ioo 0 t then comparisonKappa d α R t q else 0

theorem measurable_heatStableAmplitude : Measurable (heatStableAmplitude d α R t) :=
  Measurable.ite (measurable_fst measurableSet_Ioo) (measurable_comparisonKappa ..) measurable_const

theorem heatStableAmplitude_nonneg (q : SpaceTime d) : 0 ≤ heatStableAmplitude d α R t q := by
  unfold heatStableAmplitude
  split_ifs <;> first | exact comparisonKappa_nonneg .. | exact le_rfl

theorem integrable_heatStableAmplitude_rpow (hR : 0 < R) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun q => heatStableAmplitude d α R t q ^ p) := by
  let F := fun q : SpaceTime d => heatStableAmplitude d α R t q ^ p
  let M := (R^(-(d:ℝ)/α))^(p-1)*(R^(-(d:ℝ)/α)*(2*R)^d)
  have hm : Measurable F := measurable_heatStableAmplitude.pow_const p
  have hp0 := zero_lt_one.trans_le hp
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ q, ‖F q‖ₑ ∂((volume : Measure ℝ).prod volume)) < ∞
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  apply (lintegral_mono (g := (Ioo 0 t).indicator fun _ => ENNReal.ofReal M) ?_).trans_lt
  · rw [lintegral_indicator_const measurableSet_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  · intro s
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]
      have h (y : Fin d → ℝ) : ‖F (s,y)‖ₑ = ENNReal.ofReal ((comparisonKappa d α R t (s,y))^p) := by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (heatStableAmplitude_nonneg _) _)]
        simp only [F,heatStableAmplitude,ite_eq_left hs]
      simp_rw [h]
      exact lintegral_comparisonKappa_power_le hR hs.2 hp
    · have hn : ¬(0 < s ∧ s < t) := hs
      simp [F,heatStableAmplitude,hs,hn,Real.zero_rpow hp0.ne']

theorem integral_heatStableAmplitude_alpha (ha : 1 ≤ α) (hR : 0 < R) :
    (∫ q, heatStableAmplitude d α R t q ^ α) = ∫ s in Ioo 0 t, windowClockDensity d α R t s := by
  have hi := integrable_heatStableAmplitude_rpow (d := d) (α := α) (t := t) hR ha
  rw [show (volume : Measure (SpaceTime d)) = (volume : Measure ℝ).prod volume from rfl,integral_prod _ hi,
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs]
    have hn : 0 ≤ windowClockDensity d α R t s := by unfold windowClockDensity; rw [ite_eq_left hs]; positivity
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => Real.rpow_nonneg (heatStableAmplitude_nonneg (s,y)) _)
      ((measurable_heatStableAmplitude.pow_const α).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    simp only [heatStableAmplitude,ite_eq_left hs,comparisonKappa_rpow,lintegral_comparisonWeight ha hR hs,ENNReal.toReal_ofReal hn]
  · simp [heatStableAmplitude,hs,Real.zero_rpow (zero_lt_one.trans_le ha).ne']

noncomputable def sharpStableAmplitude (d : ℕ) (α R t : ℝ) : SpaceTime d → ℝ :=
  ((Ioo 0 t) ×ˢ (Icc (fun _ => -R) (fun _ => R))).indicator (fun _ => R^(-(d:ℝ)/α))

theorem measurable_sharpStableAmplitude : Measurable (sharpStableAmplitude d α R t) :=
  measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Icc)

theorem sharpStableAmplitude_nonneg (hR : 0 ≤ R) (q : SpaceTime d) : 0 ≤ sharpStableAmplitude d α R t q :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg hR _) _

private lemma boxVol (hR : 0 ≤ R) :
    volume (Icc (fun _ : Fin d => -R) (fun _ => R)) = ENNReal.ofReal ((2*R)^d) := by
  simp only [Real.volume_Icc_pi, show R - -R = 2*R by ring,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow (show 0 ≤ 2*R by positivity)]

private lemma sharp_indicator_power {e : ℝ} (he : 0 < e) :
    (fun q : SpaceTime d => sharpStableAmplitude d α R t q ^ e) =
      ((Ioo 0 t) ×ˢ (Icc (fun _ => -R) (fun _ => R))).indicator (fun _ => (R^(-(d:ℝ)/α))^e) := by
  ext q
  by_cases h : q ∈ (Ioo (0:ℝ) t) ×ˢ Icc (fun _ => -R) (fun _ => R) <;>
    simp [sharpStableAmplitude,h,Real.zero_rpow he.ne']

theorem integrable_sharpStableAmplitude_rpow (ha : 0 < α) (hR : 0 < R) {p : ℝ} (hp : 0 < p) :
    Integrable (fun q => sharpStableAmplitude d α R t q ^ p) := by
  rw [sharp_indicator_power hp,integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Icc)]
  apply integrableOn_const
  rw [show (volume : Measure (SpaceTime d)) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_prod,Real.volume_Ioo,boxVol hR.le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact eNorm_ne_top

theorem integral_sharpStableAmplitude_alpha (ha : 0 < α) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫ q, sharpStableAmplitude d α R t q ^ α) = (2:ℝ)^d*t := by
  rw [sharp_indicator_power ha,integral_indicator (measurableSet_Ioo.prod measurableSet_Icc),
    setIntegral_const,smul_eq_mul,measureReal_def,
    show (volume : Measure (SpaceTime d)) = (volume : Measure ℝ).prod volume from rfl,Measure.prod_prod,
    Real.volume_Ioo,sub_zero,boxVol hR.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (by positivity)]
  rw [← Real.rpow_mul hR.le,div_mul_cancel₀ _ ha.ne',Real.rpow_neg hR.le,Real.rpow_natCast,mul_pow]
  field_simp

end StablePAM.SectionFour
