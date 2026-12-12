import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The control-measure constant from (1.4). -/
namespace StablePAM

noncomputable def stableNormalization (α : ℝ) : ℝ :=
  Real.Gamma (2-α) / (α-1) * |Real.cos (Real.pi*α/2)|

theorem stableNormalization_pos {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    0 < stableNormalization α := by
  have hc : Real.cos (Real.pi*α/2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  exact mul_pos (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα2)) (sub_pos.mpr hα))
    (abs_pos.mpr hc.ne)
end StablePAM
