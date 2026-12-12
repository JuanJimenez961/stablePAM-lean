import StablePAM.Solution.Levy
import Mathlib.Basic.Real.Sign

/-! The one-sided stable generator on the absolute-value test, away from zero.
This is the deterministic calculation immediately before manuscript (4.22). -/

open MeasureTheory Set Real

namespace StablePAM

private lemma abs_jump_density (α x z : ℝ) (hx : x < 0) (hz : 0 < z) :
    α * z ^ (-1 - α) * (|x + z| - |x| - z * Real.sign x) =
      (Ioi (-x)).indicator
        (fun v : ℝ => (2 * α) * v ^ (-α) - (2 * α * (-x)) * v ^ (-1 - α)) z := by
  rw [Real.sign_of_neg hx, abs_of_neg hx]
  by_cases h : -x < z
  · rw [indicator_of_mem (show z ∈ Ioi (-x) from h), abs_of_pos (by linarith : 0 < x + z)]
    have hpow : z ^ (-1 - α) * z = z ^ (-α) := by
      rw [← Real.rpow_add_one hz.ne']
      congr 1
      ring
    rw [← hpow]
    ring
  · rw [indicator_of_notMem (show z ∉ Ioi (-x) from h), abs_of_nonpos (by linarith : x + z ≤ 0)]
    ring

/-- For x ≠ 0, the compensated absolute-value jump has an explicit Lévy integral. -/
theorem integral_abs_jump (α x : ℝ) (hα : 1 < α) (hx : x ≠ 0) :
    ∫ z, (|x + z| - |x| - z * Real.sign x) ∂levyMeasure α =
      if x < 0 then 2 / (α - 1) * (-x) ^ (1 - α) else 0 := by
  have hα0 : 0 < α := by linarith
  have hdens : Measurable fun z : ℝ => ENNReal.ofReal (α * z ^ (-1 - α)) := by fun_prop
  unfold levyMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [ite_eq_left hneg]
    have hc : 0 < -x := neg_pos.mpr hneg
    have h1 : -α < -1 := by linarith
    have h2 : -1 - α < -1 := by linarith
    have hsubset : Ioi (-x) ⊆ Ioi (0 : ℝ) := fun _ hz => hc.trans hz
    have hchange : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
        (ENNReal.ofReal (α * z ^ (-1 - α))).toReal • (|x + z| - |x| - z * Real.sign x) =
        (Ioi (-x)).indicator
          (fun v : ℝ => (2 * α) * v ^ (-α) - (2 * α * (-x)) * v ^ (-1 - α)) z := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
      have hz' : 0 < z := hz
      rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hα0.le (Real.rpow_nonneg hz'.le _))]
      exact abs_jump_density α x z hneg hz'
    rw [integral_congr_ae hchange, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsubset,
      integral_sub ((integrableOn_Ioi_rpow_of_lt h1 hc).const_mul _)
        ((integrableOn_Ioi_rpow_of_lt h2 hc).const_mul _),
      integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt h1 hc,
      integral_Ioi_rpow_of_lt h2 hc]
    rw [show -1 - α + 1 = -α by ring, show -α + 1 = 1 - α by ring]
    have he : (-x) ^ (1 - α) = (-x) ^ (-α) * (-x) := by
      rw [← Real.rpow_add_one hc.ne']
      congr 1
      ring
    rw [he]
    field_simp [ne_of_gt hα0, ne_of_gt (sub_pos.mpr hα), ne_of_lt (sub_neg.mpr hα)]
    ring
  · rw [ite_eq_right hpos.not_gt]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    have hz' : 0 < z := hz
    simp [abs_of_pos hpos, abs_of_pos (add_pos hpos hz'), Real.sign_of_pos hpos]

/-- The generator integral above is absolutely convergent away from the kink. -/
theorem integrable_abs_jump (α x : ℝ) (hα : 1 < α) (hx : x ≠ 0) :
    Integrable (fun z => |x + z| - |x| - z * Real.sign x) (levyMeasure α) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · by_contra h
    have hvalue := integral_abs_jump α x hα hx
    rw [integral_undef h, ite_eq_left hneg] at hvalue
    exact (ne_of_gt (mul_pos (div_pos (by norm_num) (sub_pos.mpr hα))
      (Real.rpow_pos_of_pos (neg_pos.mpr hneg) _))) hvalue.symm
  · apply (integrable_zero _ _ _).congr
    have hz : ∀ᵐ z ∂levyMeasure α, z ∈ Ioi (0 : ℝ) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hz] with z hz
    have hz' : 0 < z := hz
    simp [Real.sign_of_pos hpos, abs_of_pos hpos, abs_of_pos (add_pos hpos hz')]

end StablePAM

#print axioms StablePAM.integral_abs_jump

#print axioms StablePAM.integrable_abs_jump
