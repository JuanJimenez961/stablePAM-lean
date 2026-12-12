import StablePAM.Noise.StableLawRegularity

/-! Positive fractional moments below the stable index. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace StablePAM

theorem integrable_abs_rpow_of_standardStableLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] {α p : ℝ}
    (hμ : IsStandardStableLaw α μ) (hp : 0 < p) (hpα : p < α) : Integrable (fun x : ℝ => |x|^p) μ := by
  let K := 4*(1+|Real.tan (Real.pi*α/2)|)*2^α
  let f := fun x : ℝ => |x|^p
  have hf (x) : 0 ≤ f x := Real.rpow_nonneg (abs_nonneg _) _
  have hm : Measurable f := by dsimp [f]; fun_prop
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞
  simp_rw [Real.eNorm_eq_ofReal (hf _)]
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hf) hm.aemeasurable]
  have split : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext t; simp
  have disj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr fun _ a b => b.not_ge a.2
  rw [split,lintegral_union measurableSet_Ioi disj,ENNReal.add_lt_top]
  constructor
  · apply lt_of_le_of_lt (lintegral_mono fun _ => (measure_mono (subset_univ _) : μ _ ≤ μ univ)) ?_
    simp
  · have hr : -α/p < -1 := (div_lt_iff₀ hp).mpr (by linarith)
    have hi := (integrableOn_Ioi_rpow_of_lt hr zero_lt_one).const_mul K
    apply lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_))
      (lt_of_le_of_lt (lintegral_mono fun t => Real.ofReal_le_eNorm _) hi.hasFiniteIntegral)
    have htp : 0 < t := zero_lt_one.trans ht
    let r := t^(p⁻¹)
    have hrp : 0 < r := Real.rpow_pos_of_pos htp _
    have e : {x | t < f x} = {x | r < |x|} := by
      ext x
      change t < |x|^p ↔ t^p⁻¹ < |x|
      rw [← Real.rpow_lt_rpow_iff hrp.le (abs_nonneg _) hp,← Real.rpow_mul htp.le,inv_mul_cancel₀ hp.ne',Real.rpow_one]
    rw [e,← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have H := stable_tail_bound hμ (hp.trans hpα) hrp
    dsimp [r] at H
    rw [← Real.rpow_mul htp.le,show p⁻¹*(-α) = -α/p by ring] at H
    exact H

end StablePAM
