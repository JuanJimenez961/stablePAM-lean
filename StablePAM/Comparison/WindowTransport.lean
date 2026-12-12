import StablePAM.Comparison.WassersteinOne
import StablePAM.Noise.StandardStableLaw
import StablePAM.Comparison.ComparisonTime

/-! Transport between the heat-window and sharp-box stable scale laws in (4.7). -/
open MeasureTheory Set
namespace StablePAM.SectionFour
open WindowFubini

/-- Ratio of the smoothed stable scale to the scale of the sharp cube. -/
noncomputable def windowScaleRatio (d : ℕ) (α R t : ℝ) : ℝ :=
  ((∫ s in Ioo 0 t, windowClockDensity d α R t s)/((2:ℝ)^d*t))^(1/α)

theorem windowScaleRatio_bounds {d : ℕ} (hd : 1 ≤ d) {α R t : ℝ}
    (ha : 1 ≤ α) (hR : 0 < R) (ht : 0 < t) :
    0 ≤ windowScaleRatio d α R t ∧ windowScaleRatio d α R t ≤ 1 ∧
    1-windowScaleRatio d α R t ≤ windowClockError d α * Real.sqrt t / ((2:ℝ)^d*R) := by
  let g := windowClockDensity d α R t
  let V := (2:ℝ)^d
  let C := windowClockError d α * Real.sqrt t / R
  have hv : 0 < V := by dsimp [V]; positivity
  have hc : 0 ≤ windowClockError d α := by unfold windowClockError; positivity [zero_lt_one.trans_le ha]
  have hm : Measurable g := Measurable.ite measurableSet_Ioo
    (((phi_meas (boxMeasure d R) t).pow_const α).lintegral_prod_right'.ennreal_toReal.div_const _) measurable_const
  have hnn (s : ℝ) : 0 ≤ g s := by dsimp only [g,windowClockDensity]; split_ifs <;> positivity
  have he (s) (hs : s ∈ Ioo 0 t) : V-C ≤ g s ∧ g s ≤ V := by
    obtain ⟨l,u⟩ := windowClockDensity_bounds hd ha hR hs
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [hs.1] : t-s ≤ t)) hc) hR.le
    exact ⟨(sub_le_sub_left h V).trans l,u⟩
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := t))
  have hcons (k : ℝ) : IntegrableOn (fun _ : ℝ => k) (Ioo 0 t) := integrableOn_const (by simp)
  have hi : IntegrableOn g (Ioo 0 t) := (hcons V).mono' hm.aestronglyMeasurable
    (hmem.mono fun s hs => (Real.norm_of_nonneg (hnn s)).le.trans (he s hs).2)
  have lo := integral_mono_ae (hcons (V-C)) hi (hmem.mono fun s hs => (he s hs).1)
  have up := integral_mono_ae hi (hcons V) (hmem.mono fun s hs => (he s hs).2)
  simp only [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left ht.le,smul_eq_mul] at lo up
  let q := (∫ s in Ioo 0 t, g s)/(V*t)
  have hq : 0 ≤ q := div_nonneg (integral_nonneg hnn) (mul_pos hv ht).le
  have hq1 : q ≤ 1 := (div_le_one (mul_pos hv ht)).mpr (by linarith only [up])
  have hp : 0 < 1/α := by positivity [zero_lt_one.trans_le ha]
  have hlow := Real.self_le_rpow_of_le_one hq hq1 ((div_le_one (zero_lt_one.trans_le ha)).mpr ha)
  change 0 ≤ q^(1/α) ∧ q^(1/α) ≤ 1 ∧ _
  refine ⟨Real.rpow_nonneg hq _,Real.rpow_le_one hq hq1 hp.le,?_⟩
  change 1-q^(1/α) ≤ _
  apply (sub_le_sub_left hlow 1).trans
  have hb : 1-C/V ≤ q := by
    apply (le_div_iff₀ (mul_pos hv ht)).mpr
    calc
      _ = t*(V-C) := by field_simp
      _ ≤ _ := lo
  have hCV : C/V = windowClockError d α * Real.sqrt t / ((2:ℝ)^d*R) := by dsimp [C,V]; ring
  linarith only [hb,hCV]

/-- Exact equality of the transport cost for the two dilates of the same stable law,
together with the boundary-layer upper bound. -/
theorem windowStable_wasserstein {d : ℕ} (hd : 1 ≤ d) {α R t : ℝ}
    (ha : 1 < α) (ha2 : α < 2) (hR : 0 < R) (ht : 0 < t)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hlaw : IsStandardStableLaw α μ) :
    let σ := (stableNormalization α * (2:ℝ)^d*t)^(1/α)
    wassersteinOne (μ.map (windowClockScale d α (stableNormalization α) R t 0 * ·)) (μ.map (σ * ·)) =
      ENNReal.ofReal ((1-windowScaleRatio d α R t)*σ*(∫ x, |x| ∂μ)) ∧
    wassersteinOne (μ.map (windowClockScale d α (stableNormalization α) R t 0 * ·)) (μ.map (σ * ·)) ≤
      ENNReal.ofReal ((windowClockError d α * Real.sqrt t / ((2:ℝ)^d*R))*σ*(∫ x, |x| ∂μ)) := by
  let V := (2:ℝ)^d
  let c := stableNormalization α
  let m := ∫ s in Ioo 0 t, windowClockDensity d α R t s
  let σ := (c*V*t)^(1/α)
  let ℓ := windowScaleRatio d α R t
  have hc : 0 < c := stableNormalization_pos ha ha2
  have hV : 0 < V := by dsimp [V]; positivity
  have hm : 0 ≤ m := integral_nonneg fun s => by
    unfold windowClockDensity
    split_ifs <;> positivity
  have hσ : 0 ≤ σ := Real.rpow_nonneg (by positivity) _
  obtain ⟨hl,hu,he⟩ := windowScaleRatio_bounds hd ha.le hR ht
  have hfactor : windowClockScale d α c R t 0 = ℓ*σ := by
    change (c*m)^(1/α) = (m/(V*t))^(1/α)*(c*V*t)^(1/α)
    rw [← Real.mul_rpow (div_nonneg hm (by positivity)) (by positivity)]
    congr 1
    field_simp
  have hw := wassersteinOne_dilates μ (integrable_id_of_standardStableLaw hlaw ha)
    (a := ℓ*σ) (b := σ) (mul_nonneg hl hσ) hσ
  rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hσ] : ℓ*σ-σ ≤ 0),
    show -(ℓ*σ-σ) = (1-ℓ)*σ by ring] at hw
  change wassersteinOne (μ.map (windowClockScale d α c R t 0 * ·)) (μ.map (σ * ·)) = _ ∧ _
  rw [hfactor]
  refine ⟨hw,hw.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hσ) (integral_nonneg fun _ => abs_nonneg _)

end StablePAM.SectionFour
