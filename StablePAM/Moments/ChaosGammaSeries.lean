import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Summability of the Gamma coefficients of the compensated chaos expansion in Section 2. -/
open Real MeasureTheory Filter Set
namespace StablePAM

/-- Integrate Euler's Gamma integrand on a unit interval to get an exponential
lower bound with an arbitrary positive base. -/
private theorem gamma_lower_on_unit_interval {x B : ℝ} (hx : 1 ≤ x) (hB : 0 < B) :
    exp (-(B+1)) * B^(x-1) ≤ Gamma x := by
  let I := Ioc B (B+1)
  have hsub : I ⊆ Ioi 0 := fun y hy => hB.trans hy.1
  have hi := GammaIntegral_convergent (zero_lt_one.trans_le hx)
  rw [Gamma_eq_integral (zero_lt_one.trans_le hx)]
  calc
    _ = ∫ _ : ℝ in I, exp (-(B+1))*B^(x-1) := by
      simp [I, Real.volume_Ioc, Measure.real]
    _ ≤ ∫ y in I, exp (-y)*y^(x-1) := by
      apply setIntegral_mono_on (integrableOn_const (by simp [I])) (hi.mono_set hsub) measurableSet_Ioc
      intro y hy
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hy.2))
        (rpow_le_rpow hB.le hy.1.le (sub_nonneg.mpr hx)) (rpow_nonneg hB.le _) (exp_pos _).le
    _ ≤ _ := setIntegral_mono_set hi (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hy) _)) (ae_of_all _ fun _ hy => hsub hy)

/-- Any fixed polynomial and exponential weights are summable against the
Gamma denominator in (2.17), for every positive time exponent γ. -/
theorem summable_gamma_chaos_weight {D γ p : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hp : 0 < p) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k * D^n / (Gamma (((n:ℝ)+1)*γ))^(1/p)) := by
  let A := max 1 D
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  let c := p*(log A+1)/γ
  let B := exp c
  let C := exp ((B+1-(γ-1)*c)/p)
  have hB : 0 < B := exp_pos _
  have he : ∀ᶠ n : ℕ in atTop, 1 ≤ ((n:ℝ)+1)*γ := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/γ)] with n hn
    exact (div_le_iff₀ hγ).mp (by linarith : 1/γ ≤ (n:ℝ)+1)
  have hS := (summable_pow_mul_exp_neg_nat_mul k (r := 1) zero_lt_one).mul_left C
  apply Summable.of_norm_bounded_eventually hS
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with n hn
  let x := ((n:ℝ)+1)*γ
  have hx : 1 ≤ x := hn
  have hg := Gamma_pos_of_pos (zero_lt_one.trans_le hx)
  have hl := gamma_lower_on_unit_interval hx hB
  have hex : exp (-(B+1)+c*(x-1)) ≤ Gamma x := by
    simpa only [B, exp_add, ← Real.exp_mul] using hl
  have hlog := Real.log_le_log (exp_pos _) hex
  rw [Real.log_exp] at hlog
  have hcg : c*γ = p*(log A+1) := by dsimp [c]; field_simp
  have hdiff : (n:ℝ)*log A - log (Gamma x)/p ≤ (B+1-(γ-1)*c)/p - (n:ℝ) := by
    field_simp [hp.ne']
    dsimp only [x] at hlog
    nlinarith only [hlog,congrArg ((n:ℝ) * ·) hcg]
  have hterm : A^n/(Gamma x)^(1/p) ≤ C * exp (-(n:ℝ)) := by
    calc
      A^n/(Gamma x)^(1/p) = exp ((n:ℝ)*log A-log (Gamma x)/p) := by
        rw [exp_sub,exp_nat_mul,exp_log hA,rpow_def_of_pos hg]
        congr 2
        ring
      _ ≤ _ := (exp_le_exp.mpr hdiff).trans_eq (by rw [sub_eq_add_neg, exp_add])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hg.le] : 0 ≤ (n:ℝ)^k*D^n/(Gamma x)^(1/p))]
  calc
    _ ≤ (n:ℝ)^k * (A^n / (Gamma x)^(1/p)) := by
      rw [← mul_div_assoc]
      gcongr
      exact le_max_right _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq (by ring_nf)

/-- Summability in the exact normalization of the ordered-time integral. The
factor β can be any fixed nonnegative number, and k=1 gives the n-weighted
series used to compare two small-mark cutoffs. -/
theorem summable_scaled_gamma_chaos {A β γ p T : ℝ} (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hp : 0 < p) (hT : 0 ≤ T) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k * β^n *
      (A^n * (Gamma γ)^(n+1) * T^((n:ℝ)*γ) / Gamma (((n:ℝ)+1)*γ))^(1/p)) := by
  let G := Gamma γ
  let D := A*G*T^γ
  have hG : 0 ≤ G := (Gamma_pos_of_pos hγ).le
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hA hG) (rpow_nonneg hT _)
  have H := (summable_gamma_chaos_weight (mul_nonneg hβ (rpow_nonneg hD (1/p))) hγ hp k).mul_left (G^(1/p))
  apply H.congr
  intro n
  have hn := (Gamma_pos_of_pos (show 0 < ((n:ℝ)+1)*γ by positivity)).le
  have he : A^n * (Gamma γ)^(n+1) * T^((n:ℝ)*γ) = D^n * G := by
    rw [mul_comm (n:ℝ) γ, Real.rpow_mul_natCast hT, pow_succ]
    dsimp [D,G]
    simp only [mul_pow]
    ring
  rw [he, Real.div_rpow (mul_nonneg (pow_nonneg hD _) hG) hn,
    Real.mul_rpow (pow_nonneg hD _) hG, ← Real.rpow_natCast_mul hD, mul_comm (n:ℝ) (1/p),
    Real.rpow_mul_natCast hD, mul_pow]
  ring

end StablePAM
