import StablePAM.Moments.MomentBound

/-! Deterministic estimates for the retained marks in the Section 4 lower bound. -/

open MeasureTheory Set Real

namespace StablePAM

noncomputable def markPsi (α x : ℝ) : ℝ := x ^ α - 1 - α * (x - 1)

/-- The normalized convexity remainder increases on [1,∞). -/
theorem markPsi_ratio_monotone {α : ℝ} (hα : 1 < α) :
    MonotoneOn (fun x : ℝ => markPsi α x / x ^ α) (Ici 1) := by
  have hd (x : ℝ) (hx : 1 ≤ x) := by
    have hp := Real.hasDerivAt_rpow_const (x := x) (Or.inr hα.le)
    exact (((hp.sub_const 1).sub (((hasDerivAt_id x).sub_const 1).const_mul α)).div hp
      (Real.rpow_pos_of_pos (by linarith : 0 < x) α).ne')
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx1 : 1 ≤ x := interior_subset hx
    change 0 ≤ deriv (fun x : ℝ => (x ^ α - 1 - α * (x - 1)) / x ^ α) x
    apply LE.le.trans_eq _ (hd x hx1).deriv.symm
    dsimp
    apply div_nonneg _ (sq_nonneg _)
    have hxpow : x ^ α = x ^ (α - 1) * x := by
      convert Real.rpow_add_one (by linarith : x ≠ 0) (α - 1) using 1
      rw [sub_add_cancel]
    rw [hxpow]
    have h := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ α)
      (sub_nonneg.mpr hα.le)) (Real.rpow_nonneg (by linarith : 0 ≤ x) (α - 1)))
      (sub_nonneg.mpr hx1)
    nlinarith only [h]

theorem markPsi_constant_pos {α : ℝ} (hα : 1 < α) : 0 < markPsi α 2 / 2 ^ α := by
  apply div_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
  have h := one_add_mul_self_lt_rpow_one_add (s := (1 : ℝ)) (by norm_num) (by norm_num) hα
  norm_num [markPsi] at h ⊢
  linarith

/-- (4.26). Take aᵢ = βζᵢ for the retained marks. The empty sum is included. -/
theorem markPsi_retained_sum {ι : Type*} (J : Finset ι) (a : ι → ℝ)
    {α c u : ℝ} (hα : 1 < α) (hc : 0 < c) (hu : 0 ≤ u)
    (hmarks : ∀ i ∈ J, 2 ≤ c * a i) (hsum : c * ∑ i ∈ J, a i ≤ u) :
    markPsi α 2 / 2 ^ α * c ^ α * ∑ i ∈ J, a i ^ α ≤ markPsi α u := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp only [Finset.sum_empty, mul_zero]
    have h := one_add_mul_self_le_rpow_one_add (s := u - 1) (by linarith) hα.le
    rw [show 1 + (u - 1) = u by ring] at h
    unfold markPsi
    linarith
  have ha (i) (hi : i ∈ J) : 0 ≤ a i := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hc h, hmarks i hi]
  let S := ∑ i ∈ J, a i
  have hS : 0 ≤ S := Finset.sum_nonneg ha
  have hmem (i) (hi : i ∈ J) : a i ≤ S := Finset.single_le_sum ha hi
  have htwo : 2 ≤ u := (hmarks j hj).trans ((mul_le_mul_of_nonneg_left (hmem j hj) hc.le).trans hsum)
  have hfactor (v : ℝ) (hv : 0 ≤ v) : v ^ α = v ^ (α - 1) * v := by
    simpa only [sub_add_cancel] using Real.rpow_add_one' (y := α - 1) hv (by linarith)
  have hpows : ∑ i ∈ J, a i ^ α ≤ S ^ α := by
    rw [hfactor S hS, show S ^ (α - 1) * S = ∑ i ∈ J, S ^ (α - 1) * a i by
      rw [← Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro i hi
    rw [hfactor _ (ha i hi)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (ha i hi) (hmem i hi) (sub_nonneg.mpr hα.le)) (ha i hi)
  have hratio := markPsi_ratio_monotone hα (show (2 : ℝ) ∈ Ici 1 by norm_num)
    (show u ∈ Ici 1 by change 1 ≤ u; linarith) htwo
  calc
    _ ≤ markPsi α 2 / 2 ^ α * (c ^ α * S ^ α) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpows
        (mul_nonneg (markPsi_constant_pos hα).le (Real.rpow_nonneg hc.le _))
    _ ≤ markPsi α 2 / 2 ^ α * u ^ α := by
      rw [← Real.mul_rpow hc.le hS]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hc.le hS) hsum (by linarith)) (markPsi_constant_pos hα).le
    _ ≤ _ := (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < u) α)).mp hratio

/-- Critical mark moment on an arbitrary positive band (L,U]. -/
theorem critical_mark_band {α β L U : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hL : 0 < L) (hLU : L ≤ U) :
    ∫⁻ z, weight β L U z ^ α ∂levyMeasure α = ENNReal.ofReal (α * β ^ α * log (U / L)) := by
  simp_rw [weight_rpow hβ hL.le hα]
  rw [lintegral_indicator_rpow_levyMeasure hα.le _ _ measurableSet_Ioc
    (show Ioc L U ⊆ Ioi (0 : ℝ) from fun z hz => hL.trans hz.1)]
  rw [show α - 1 - α = -1 by ring]
  simp only [Real.rpow_neg_one]
  have hi : IntervalIntegrable (fun z : ℝ => z⁻¹) volume L U :=
    (continuousOn_inv₀.mono (by
      intro z hz
      rw [uIcc_of_le hLU] at hz
      exact (hL.trans_le hz.1).ne')).intervalIntegrable
  have hC := mul_nonneg hα.le (Real.rpow_nonneg hβ α)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _).1
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz =>
      mul_nonneg hC (inv_nonneg.mpr (hL.trans hz.1).le))),
    ← intervalIntegral.integral_of_le hLU, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hL (hL.trans_le hLU)]

/-- The mark integral following (4.26), with the two β factors in its endpoints cancelled. -/
theorem retained_mark_log_integral {α β R ι K : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hR : 0 < R) (hK : 0 < K) (hband : K ≤ R ^ ι) :
    ∫⁻ z, weight β (K / β) (R ^ ι / β) z ^ α ∂levyMeasure α =
      ENNReal.ofReal (α * β ^ α * (ι * log R - log K)) := by
  rw [critical_mark_band hα hβ.le (div_pos hK hβ) (div_le_div_of_nonneg_right hband hβ.le),
    div_div_div_cancel_right₀ hβ.ne', Real.log_div (Real.rpow_pos_of_pos hR _).ne' hK.ne',
    Real.log_rpow hR]

end StablePAM
