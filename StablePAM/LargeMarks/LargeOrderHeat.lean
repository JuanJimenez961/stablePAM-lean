import StablePAM.LargeMarks.LargeFirstHeat
import StablePAM.Moments.ChaosGammaSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! The flat time simplex for successive large marks. The flat initial condition
produces Γ(1+nγ) after n insertions. -/
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace StablePAM

noncomputable def largeOrderTime (γ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t^((n:ℝ)*γ) / Gamma (1+(n:ℝ)*γ)

lemma largeOrderTime_nonneg {γ t : ℝ} (hγ : 0<γ) (ht : 0≤t) (n : ℕ) :
    0 ≤ largeOrderTime γ n t := by
  unfold largeOrderTime
  exact div_nonneg (rpow_nonneg ht _) (Gamma_pos_of_pos (by positivity)).le

theorem largeOrderHeat_step {d : ℕ} {p t : ℝ} (hp : 0<p) (hg : 0<heatChaosGamma d p)
    (ht : 0≤t) (x : Fin d → ℝ) (n : ℕ) :
    (∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y^p * ENNReal.ofReal (largeOrderTime (heatChaosGamma d p) n s)) =
      ENNReal.ofReal (heatChaosHp d p * Gamma (heatChaosGamma d p) * largeOrderTime (heatChaosGamma d p) (n+1) t) := by
  let γ := heatChaosGamma d p
  let H := heatChaosHp d p
  have hH : 0≤H := (heatChaosHp_pos hp).le
  have hu : 0 < 1+(n:ℝ)*γ := by positivity
  have hden := Gamma_pos_of_pos hu
  rcases ht.eq_or_lt with rfl | ht
  · simp [largeOrderTime,Real.zero_rpow (show ((n:ℝ)+1)*heatChaosGamma d p ≠ 0 by positivity)]
  have heβ := lintegral_scaled_beta (v := γ) hu hg ht
  have hex : (1+(n:ℝ)*γ)+γ-1 = ((n+1:ℕ):ℝ)*γ := by push_cast; ring
  have hex' : (1+(n:ℝ)*γ)+γ = 1+((n+1:ℕ):ℝ)*γ := by push_cast; ring
  simp only [sub_zero,add_sub_cancel_left,hex,hex'] at heβ
  have hspace (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∫⁻ y, heat (t-s) x y^p * ENNReal.ofReal (largeOrderTime γ n s)) =
      ENNReal.ofReal (H/Gamma (1+(n:ℝ)*γ)) * ENNReal.ofReal (s^((n:ℝ)*γ)*(t-s)^(γ-1)) := by
    simp_rw [heat_rpow_eq_rescaled hp (sub_pos.mpr hs.2)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      heat_lintegral_eq_one (div_pos (sub_pos.mpr hs.2) hp),mul_one,
      ← ENNReal.ofReal_mul (mul_nonneg hH (rpow_nonneg (sub_pos.mpr hs.2).le _)),
      ← ENNReal.ofReal_mul (div_nonneg hH hden.le)]
    congr 1
    dsimp only [largeOrderTime,H,γ]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hspace, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heβ,
    ← ENNReal.ofReal_mul (div_nonneg hH hden.le)]
  congr 1
  change _ = H * Gamma γ * largeOrderTime γ (n+1) t
  unfold largeOrderTime
  field_simp [hden.ne']

/-- The moment bound resulting from a flat Volterra recursion with a heat kernel to power p. -/
theorem largeOrderHeat_induction {d : ℕ} {p T A D : ℝ} (hp : 0<p) (hg : 0<heatChaosGamma d p)
    (hA : 0≤A) (hD : 0≤D) (E : ℕ → ℝ → (Fin d → ℝ) → ℝ≥0∞)
    (hzero : ∀ t, 0≤t → t≤T → ∀ x, E 0 t x ≤ ENNReal.ofReal A)
    (hstep : ∀ n t, 0≤t → t≤T → ∀ x, E (n+1) t x ≤ ENNReal.ofReal D *
      ∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y^p * E n s y)
    (n : ℕ) (t : ℝ) (ht : 0≤t) (htT : t≤T) (x : Fin d → ℝ) :
    E n t x ≤ ENNReal.ofReal (A*(D*heatChaosHp d p*Gamma (heatChaosGamma d p))^n *
      largeOrderTime (heatChaosGamma d p) n t) := by
  let γ := heatChaosGamma d p
  let H := heatChaosHp d p
  induction n generalizing t x with
  | zero => simpa [largeOrderTime] using hzero t ht htT x
  | succ n ih =>
    let C := A*(D*H*Gamma γ)^n
    have hC : 0≤C := mul_nonneg hA (pow_nonneg (mul_nonneg (mul_nonneg hD (heatChaosHp_pos hp).le) (Gamma_pos_of_pos hg).le) _)
    have hconv : (∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y^p * E n s y) ≤
        ENNReal.ofReal C * ENNReal.ofReal (H*Gamma γ*largeOrderTime γ (n+1) t) := by
      rw [← largeOrderHeat_step hp hg ht x n]
      simp_rw [← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioo fun s hs => lintegral_mono fun y => ?_
      rw [mul_left_comm]
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_mul hC]
      exact ih s hs.1.le (hs.2.le.trans htT) y
    apply (hstep n t ht htT x).trans ((mul_le_mul' le_rfl hconv).trans_eq _)
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hD]
    congr 1
    dsimp only [C,H,γ]
    ring

/-- Uniform exponential weights are summable against the flat Gamma denominator.
For the heat kernel γ ≤ 1, so eventual Gamma monotonicity compares with the
already established point-source series. -/
theorem summable_largeOrderGamma {D γ p : ℝ} (hD : 0≤D) (hγ : 0<γ) (hγ1 : γ≤1) (hp : 0<p) :
    Summable fun n : ℕ => D^n / (Gamma (1+(n:ℝ)*γ))^(1/p) := by
  have H : Summable (fun n : ℕ => D^n / (Gamma (((n:ℝ)+1)*γ))^(1/p)) := by
    simpa using summable_gamma_chaos_weight hD hγ hp 0
  apply Summable.of_norm_bounded_eventually H
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/γ)] with n hn
  have harg : 2 ≤ ((n:ℝ)+1)*γ := by
    have := (div_le_iff₀ hγ).mp hn
    linarith only [this, hγ, add_mul (n:ℝ) 1 γ, one_mul γ]
  have hle : ((n:ℝ)+1)*γ ≤ 1+n*γ := by linarith only [hγ1,add_mul (n:ℝ) 1 γ,one_mul γ]
  have hpos : 0 < Gamma (1+(n:ℝ)*γ) := Gamma_pos_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hD _) (rpow_pos_of_pos hpos _).le)]
  gcongr
  exact Gamma_strictMonoOn_Ici.monotoneOn harg (harg.trans hle) hle

/-- Taking the p-th root of the ordered-time bound separates the mark mass
from the coefficient depending only on the time horizon and the fixed parameters. -/
theorem largeOrderTime_root_bound {γ p A D H m t T : ℝ} (hγ : 0<γ) (hp : 0<p)
    (hA : 0≤A) (hD : 0≤D) (hH : 0≤H) (hm : 0≤m) (ht : 0≤t) (htT : t≤T) (n : ℕ) :
    (A*((D*m)*H*Gamma γ)^n * largeOrderTime γ n t)^(1/p) ≤
      A^(1/p)*((D*H*Gamma γ*T^γ)^(1/p)*m^(1/p))^n /
        (Gamma (1+(n:ℝ)*γ))^(1/p) := by
  let D' := D*H*Gamma γ*T^γ
  have hG := (Gamma_pos_of_pos hγ).le
  have hden := Gamma_pos_of_pos (show 0<1+(n:ℝ)*γ by positivity)
  have hD' : 0≤D' := by dsimp [D']; positivity [ht.trans htT]
  have ht' := rpow_le_rpow ht htT (mul_nonneg (Nat.cast_nonneg n) hγ.le)
  calc
    _ ≤ (A*((D*m)*H*Gamma γ)^n * largeOrderTime γ n T)^(1/p) := by
      unfold largeOrderTime
      gcongr
    _ = (A*(D'*m)^n/Gamma (1+(n:ℝ)*γ))^(1/p) := by
      congr 1
      unfold largeOrderTime
      rw [mul_comm (n:ℝ) γ, Real.rpow_mul_natCast (ht.trans htT)]
      dsimp only [D']
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [Real.div_rpow (by positivity) hden.le, Real.mul_rpow hA (by positivity),
        ← Real.rpow_natCast_mul (mul_nonneg hD' hm), mul_comm (n:ℝ) (1/p),
        Real.rpow_mul_natCast (mul_nonneg hD' hm), Real.mul_rpow hD' hm]

/-- The positive-order Gamma majorant has a total bounded by a constant times
the first power of the mark norm, uniformly for marks with norm at most L. -/
theorem largeOrderGamma_bounded_sum {K c L v γ p : ℝ} (hK : 0≤K) (hc : 0≤c) (hv : 0≤v)
    (hvL : v≤L) (hγ : 0<γ) (hγ1 : γ≤1) (hp : 0<p) :
    (∑' n : ℕ, K*(c*v)^(n+1)/(Gamma (1+((n+1:ℕ):ℝ)*γ))^(1/p)) ≤
      (∑' n : ℕ, K*(c*max 1 L)^(n+1)/(Gamma (1+((n+1:ℕ):ℝ)*γ))^(1/p))*v := by
  let M := max 1 L
  have hM : 0≤M := zero_le_one.trans (le_max_left ..)
  let f (r : ℝ) (n : ℕ) := K*(c*r)^n/(Gamma (1+(n:ℝ)*γ))^(1/p)
  have hsum (r : ℝ) (hr : 0≤r) : Summable (fun n : ℕ => f r (n+1)) := by
    apply (summable_nat_add_iff 1).mpr
    simpa [f,mul_div_assoc] using (summable_largeOrderGamma (mul_nonneg hc hr) hγ hγ1 hp).mul_left K
  rw [← tsum_mul_right]
  apply (hsum v hv).tsum_le_tsum _ ((hsum M hM).mul_right v)
  intro n
  have hvn : v^n ≤ M^(n+1) := (pow_le_pow_left₀ hv (hvL.trans (le_max_right ..)) n).trans
    (pow_le_pow_right₀ (le_max_left ..) (Nat.le_succ n))
  have hden : 0 ≤ (Gamma (1+((n+1:ℕ):ℝ)*γ))^(1/p) := (rpow_pos_of_pos (Gamma_pos_of_pos (by positivity)) _).le
  dsimp [f]
  rw [div_mul_eq_mul_div, mul_pow, mul_pow]
  apply div_le_div_of_nonneg_right _ hden
  rw [pow_succ v]
  calc
    _ = (K*c^(n+1)*v^n)*v := by ring
    _ ≤ (K*c^(n+1)*M^(n+1))*v := by gcongr
    _ = _ := by ring

end StablePAM
