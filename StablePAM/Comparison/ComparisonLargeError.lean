import StablePAM.Comparison.ComparisonErrorEnvelope

/-! The large-mark rate in (4.12), for the actual probability-first cutoff term. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal
namespace StablePAM.SectionFour
attribute [local irreducible] compensatedM cutoffSol comparisonKappa
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t : ℝ}

private theorem big_mark_at {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (ha : 1 < α) (hb : 0 < b) :
    (∫⁻ z in Ioi b, ‖jumpRemainder f x (c*z)‖ₑ ∂levyMeasure α) ≤
      ENNReal.ofReal (2*(α/(α-1)*b^(1-α)))*ENNReal.ofReal c := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← lintegral_levy_large_one ha hb,
    mul_right_comm,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro z hz
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_mul (by positivity),mul_assoc]
  exact ENNReal.ofReal_le_ofReal (abs_jumpRemainder_linear hf x (mul_nonneg hc (hb.trans hz).le))

/-- Absolute error over the excluded marks z>b, with the exact spatial power in R. -/
theorem large_mark_abs_envelope (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 < t)
    {v : ℝ → ℝ → ℝ} (hv : Measurable (uncurry v)) (hvx : Measurable (uncurry fun s => deriv (v s)))
    (hlip : ∀ s ∈ Ioo 0 t, LipschitzWith 1 (v s)) :
    (∫⁻ w, ‖markErrorIntegrand N α β a b R t v w‖ₑ
        ∂((P.prod ((volume.restrict (Ioo 0 t)).prod volume)).prod ((levyMeasure α).restrict (Ioi b)))) ≤
      ENNReal.ofReal ((2*(α/(α-1))*(2:ℝ)^d*t)*(R^((d:ℝ)/α)/b)^(α-1)) := by
  have hb := ha.trans_le hab
  let A := 2*(α/(α-1)*b^(1-α))
  have hA : 0 ≤ A := by dsimp [A]; positivity [sub_pos.mpr hα,zero_lt_one.trans hα]
  let M := R^(-(d:ℝ)/α)*(2*R)^d
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have H (s) (hs : s ∈ Ioo 0 t) (y : Fin d → ℝ) :
      (∫⁻ ω, ∫⁻ z in Ioi b, ‖markErrorIntegrand N α β a b R t v ((ω,(s,y)),z)‖ₑ ∂levyMeasure α ∂P) ≤
      ENNReal.ofReal A * ENNReal.ofReal (comparisonKappa d α R t (s,y)) := by
    let k := comparisonKappa d α R t (s,y)
    let U := fun ω => cutoffSol α β a b (N ω) (s,y)
    have hk : 0 ≤ k := comparisonKappa_nonneg ..
    calc
      _ ≤ ∫⁻ ω, (ENNReal.ofReal A*ENNReal.ofReal k)*U ω ∂P := by
        apply lintegral_mono; intro ω
        have h := big_mark_at (hlip s hs) (compensatedM α β a b R t s (N ω))
          (mul_nonneg hk (ENNReal.toReal_nonneg (a := U ω))) hα hb
        rw [ENNReal.ofReal_mul hk,← mul_assoc] at h
        exact h.trans (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le)
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          show (∫⁻ ω, U ω ∂P) = 1 from lintegral_cutoffSol hN hα hβ ha hab hs.1.le y,mul_one]
  have h := markErrorEnvelope hv hvx (Ioi b) (H := fun _ => ENNReal.ofReal A*ENNReal.ofReal M)
    (fun s hs => (lintegral_mono (H s hs)).trans_eq (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_comparisonKappa hR hs.2]))
  rw [setLIntegral_const,Real.volume_Ioo,sub_zero] at h
  apply h.trans_eq
  rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [A,M]
  have hr : R^(-(d:ℝ)/α)*R^d = (R^((d:ℝ)/α))^(α-1) := by
    rw [← Real.rpow_natCast R d,← Real.rpow_add hR,← Real.rpow_mul hR.le]
    congr 1; field_simp; ring
  have hbp : b^(1-α) = (b^(α-1))⁻¹ := by rw [← Real.rpow_neg hb.le]; congr 1; ring
  rw [mul_pow,Real.div_rpow (Real.rpow_nonneg hR.le _) hb.le,hbp]
  linear_combination (norm := ring_nf) (2*(α/(α-1))*(2:ℝ)^d*t*(b^(α-1))⁻¹)*hr

theorem comparisonMarkError_large (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 < t)
    {v : ℝ → ℝ → ℝ} (hv : Measurable (uncurry v)) (hvx : Measurable (uncurry fun s => deriv (v s)))
    (hlip : ∀ s ∈ Ioo 0 t, LipschitzWith 1 (v s)) :
    Integrable (fun w : Ω × ErrorSpace d => ∫ z in Ioi b,
      markErrorIntegrand N α β a b R t v (w,z) ∂levyMeasure α) (P.prod ((volume.restrict (Ioo 0 t)).prod volume)) ∧
    ‖comparisonMarkError N P α β a b R t (Ioi b) v‖ₑ ≤
      ENNReal.ofReal ((2*(α/(α-1))*(2:ℝ)^d*t)*(R^((d:ℝ)/α)/b)^(α-1)) :=
  (comparisonMarkError_of_envelope hv hvx _ ENNReal.ofReal_ne_top
    (large_mark_abs_envelope hN hα hβ ha hab hR ht hv hvx hlip)).2

end StablePAM.SectionFour
