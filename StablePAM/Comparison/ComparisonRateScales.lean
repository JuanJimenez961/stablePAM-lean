import StablePAM.Comparison.RetainedLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Calibration of the upper mark cutoff and absorption of the spatial error in the two coupling ranges. -/
open Real
namespace StablePAM.SectionFour

noncomputable def comparisonCutoffExponent (d : ℕ) (α : ℝ) : ℝ := (d:ℝ)/α+1/(α-1)
noncomputable def comparisonCutoff (d : ℕ) (α R : ℝ) : ℝ := R^(comparisonCutoffExponent d α)
noncomputable def comparisonBudget (d : ℕ) (α : ℝ) : ℝ := (α*comparisonCutoffExponent d α)⁻¹
noncomputable def comparisonRate (α β R : ℝ) : ℝ := β^α*log R

theorem comparisonCutoffExponent_pos {d : ℕ} {α : ℝ} (ha : 1 < α) : 0 < comparisonCutoffExponent d α := by
  unfold comparisonCutoffExponent
  positivity [zero_lt_one.trans ha,sub_pos.mpr ha]

theorem comparisonBudget_pos {d : ℕ} {α : ℝ} (ha : 1 < α) : 0 < comparisonBudget d α :=
  inv_pos.mpr (mul_pos (zero_lt_one.trans ha) (comparisonCutoffExponent_pos ha))

theorem comparisonCutoff_ge_one {d : ℕ} {α R : ℝ} (ha : 1 < α) (hr : 1 ≤ R) : 1 ≤ comparisonCutoff d α R :=
  Real.one_le_rpow hr (comparisonCutoffExponent_pos ha).le

theorem comparisonCutoff_tail {d : ℕ} {α R : ℝ} (ha : 1 < α) (hr : 0 < R) :
    (R^((d:ℝ)/α)/(comparisonCutoff d α R))^(α-1) = R⁻¹ := by
  unfold comparisonCutoff comparisonCutoffExponent
  rw [← Real.rpow_sub hr,← Real.rpow_mul hr.le]
  have he : ((d:ℝ)/α-((d:ℝ)/α+1/(α-1)))*(α-1) = -1 := by field_simp [sub_pos.mpr ha |>.ne']; ring
  rw [he,Real.rpow_neg_one]

theorem comparisonCutoff_budget {d : ℕ} {α β R : ℝ} (ha : 1 < α) (hr : 0 < R)
    (hbudget : comparisonRate α β R ≤ comparisonBudget d α) :
    α*β^α*log (comparisonCutoff d α R) ≤ 1 := by
  have H := (le_div_iff₀ (mul_pos (zero_lt_one.trans ha) (comparisonCutoffExponent_pos (d := d) ha))).mp
    (show comparisonRate α β R ≤ 1/(α*comparisonCutoffExponent d α) by simpa [comparisonBudget,one_div] using hbudget)
  rw [comparisonCutoff,Real.log_rpow hr]
  unfold comparisonRate at H
  linarith only [H]

theorem comparisonCutoff_critical_rate {d : ℕ} {α β R : ℝ} (ha : 1 < α) (hβ : 0 ≤ β) (hR : exp 1 ≤ R) :
    β^α*(1+log (comparisonCutoff d α R)) ≤ (1+comparisonCutoffExponent d α)*comparisonRate α β R := by
  have hr := (Real.exp_pos _).trans_le hR
  have hlog := (Real.le_log_iff_exp_le hr).mpr hR
  rw [comparisonCutoff,Real.log_rpow hr,comparisonRate]
  linarith only [mul_nonneg (Real.rpow_nonneg hβ α) (sub_nonneg.mpr hlog)]

private theorem cross_spatial_le {d : ℕ} {α R : ℝ} (hd : 1 ≤ d) (ha : 1 < α) (hr : 1 ≤ R) :
    R^(-(d:ℝ)*(α-1)/α) ≤ R^((-1/α)*(α-1)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply Real.rpow_le_rpow_of_exponent_le hr
  have H := mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr ha.le)
  rw [show (-1/α)*(α-1)=-(1*(α-1))/α by ring]
  exact div_le_div_of_nonneg_right (by linarith only [H]) (zero_lt_one.trans ha).le

theorem cross_le_critical_of_branch {d : ℕ} {α β R : ℝ} (hd : 1 ≤ d) (ha : 1 < α)
    (hr : 1 ≤ R) (hbranch : R^(-1/α) ≤ β) : β*R^(-(d:ℝ)*(α-1)/α) ≤ β^α := by
  have hr' := zero_lt_one.trans_le hr
  have hb := (Real.rpow_pos_of_pos hr' _).trans_le hbranch
  have H := Real.rpow_le_rpow (Real.rpow_nonneg hr'.le _) hbranch (sub_nonneg.mpr ha.le)
  rw [← Real.rpow_mul hr'.le] at H
  apply (mul_le_mul_of_nonneg_left ((cross_spatial_le hd ha hr).trans H) hb.le).trans_eq
  rw [mul_comm,← Real.rpow_add_one hb.ne',sub_add_cancel]

theorem cross_le_critical_add_inverse {d : ℕ} {α β R : ℝ} (hd : 1 ≤ d) (ha : 1 < α)
    (hb : 0 ≤ β) (hr : 1 ≤ R) : β*R^(-(d:ℝ)*(α-1)/α) ≤ β^α + R⁻¹ := by
  have hr' := zero_lt_one.trans_le hr
  rcases le_total (R^(-1/α)) β with H | H
  · exact (cross_le_critical_of_branch hd ha hr H).trans (le_add_of_nonneg_right (inv_nonneg.mpr hr'.le))
  · have h := mul_le_mul H (cross_spatial_le hd ha hr) (Real.rpow_nonneg hr'.le _) (Real.rpow_nonneg hr'.le _)
    rw [← Real.rpow_add hr',show -1/α+(-1/α)*(α-1)=-1 by field_simp [(zero_lt_one.trans ha).ne']; ring,
      Real.rpow_neg_one] at h
    exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg hb _))

theorem cross_le_of_large_branch {d : ℕ} {α β R : ℝ} (hd : 1 ≤ d) (ha : 1 < α) (hr : 1 ≤ R)
    (hbranch : R^(-(3/(4*α))) ≤ β) : β*R^(-(d:ℝ)*(α-1)/α) ≤ β^α := by
  apply cross_le_critical_of_branch hd ha hr
  apply (Real.rpow_le_rpow_of_exponent_le hr _).trans hbranch
  field_simp [(zero_lt_one.trans ha).ne']; linarith

theorem rate_le_of_small_branch {α β R : ℝ} (ha : 1 < α) (hb : 0 ≤ β) (hr : 0 < R)
    (hR : 1 ≤ R) (hbranch : β ≤ R^(-(3/(4*α)))) : comparisonRate α β R ≤ 4*R^(-(1:ℝ)/2) := by
  have h := Real.rpow_le_rpow hb hbranch (zero_lt_one.trans ha).le
  rw [← Real.rpow_mul hr.le,show -(3/(4*α))*α=-(3:ℝ)/4 by field_simp [(zero_lt_one.trans ha).ne'] ] at h
  have hlog := Real.log_le_rpow_div hr.le (by norm_num : (0:ℝ)<1/4)
  apply (mul_le_mul h hlog (Real.log_nonneg hR) (Real.rpow_nonneg hr.le _)).trans_eq
  rw [show R^((1:ℝ)/4)/(1/4) = 4*R^((1:ℝ)/4) by ring,← mul_left_comm,← Real.rpow_add hr]
  norm_num

end StablePAM.SectionFour
