import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Deterministic rates for the spatial block mesh in Section 5. -/
open Real Filter
open scoped Topology
namespace StablePAM

noncomputable def spatialBlockRadius (d : ℕ) (t R : ℝ) : ℝ := sqrt (2*t*d*log R)

lemma tendsto_rpow_mul_log_rpow {a : ℝ} (ha : a<0) (p : ℝ) :
    Tendsto (fun R : ℝ => R^a*(log R)^p) atTop (𝓝 0) := by
  apply ((isLittleO_log_rpow_rpow_atTop p (neg_pos.mpr ha)).tendsto_div_nhds_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [Pi.div_apply,Real.rpow_neg hR.le,div_inv_eq_mul,mul_comm]

lemma spatialBlockScale_geometry {d : ℕ} {t φ : ℝ} (hd : 0<d) (ht : 0<t) (hφ : 0<φ) (hφ1 : φ≤1) :
    ∀ᶠ R : ℝ in atTop, 0<spatialBlockRadius d t R ∧ 4*spatialBlockRadius d t R ≤ R^φ ∧ R^φ≤R := by
  have hc : 0 < 2*t*d := by positivity
  have hlim := (tendsto_rpow_mul_log_rpow (neg_neg_of_pos hφ) (1/2)).const_mul (4*(2*t*d)^(1/2:ℝ))
  filter_upwards [eventually_gt_atTop (1:ℝ),hlim.eventually (gt_mem_nhds (by simp : (4*(2*t*d)^(1/2:ℝ))*0<1))] with R hR H
  have hr := zero_lt_one.trans hR
  have hl := Real.log_pos hR
  have hL : spatialBlockRadius d t R = (2*t*d)^(1/2:ℝ)*(log R)^(1/2:ℝ) := by
    rw [spatialBlockRadius,sqrt_eq_rpow,Real.mul_rpow hc.le hl.le]
  refine ⟨by rw [hL]; positivity,?_,(Real.rpow_le_rpow_of_exponent_le hR.le hφ1).trans_eq (Real.rpow_one _)⟩
  rw [hL]
  simp only [Real.rpow_neg hr.le] at H
  apply (le_of_mul_le_mul_right (a := (R^φ)⁻¹) (by simpa [mul_assoc,mul_comm,mul_left_comm,(Real.rpow_pos_of_pos hr φ).ne'] using H.le) (by positivity))

lemma inv_coupling_le_log {α β R : ℝ} (ha : 0<α) (hb : 0<β) (hR : 1<R)
    (hbudget : 1≤β^α*log R) : β⁻¹ ≤ (log R)^(1/α) := by
  have h := Real.rpow_le_rpow zero_le_one hbudget (one_div_pos.mpr ha).le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.log_pos hR).le,←Real.rpow_mul hb.le,show α*(1/α)=1 by field_simp,Real.rpow_one] at h
  exact (inv_le_iff_one_le_mul₀ hb).mpr (by simpa [mul_comm] using h)

/-- Normalized sum of the two block errors tends to zero with the manuscript mesh. -/
theorem spatialBlockScale_errors {d : ℕ} {α q φ t M : ℝ} (hd : 0<d) (ha : 0<α) (hq : 0<q) (ht : 0<t)
    (hφ : (d:ℝ)*(1-q/α)<φ) (hM : 0≤M) :
    Tendsto (fun R : ℝ => (R^(-(d:ℝ)/α)*(log R)^(1/α)) *
      (12*(d:ℝ)*exp (-(spatialBlockRadius d t R)^2/(2*t))*(2*R)^d +
       2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*(spatialBlockRadius d t R)^((d:ℝ)*(1-1/q))*
         (2*(d:ℝ)*4^d*R^d*(spatialBlockRadius d t R)/R^φ)^(1/q))) atTop (𝓝 0) := by
  let κ := (d:ℝ)*(1-1/q)
  let c := 2*t*d
  let A := 2*(d:ℝ)*4^d
  let K := (2:ℝ)^(1/q)*3^κ*M^(1/q)*A^(1/q)*c^((κ+1/q)/2)
  have hc : 0<c := by dsimp [c]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have hneg : -(d:ℝ)/α+(d-φ)/q<0 := by
    have h' : (d:ℝ)-φ<d*q/α := by linarith only [hφ,show (d:ℝ)*(1-q/α)=d-d*q/α by ring]
    have h'' : ((d:ℝ)-φ)/q<d/α := (div_lt_iff₀ hq).mpr (by linarith only [h',show (d:ℝ)*q/α=d/α*q by ring])
    rw [neg_div]; linarith
  have hlim₁ := (tendsto_rpow_mul_log_rpow (show -(d:ℝ)/α<0 by exact div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hd)) ha) (1/α)).const_mul (12*(d:ℝ)*2^d)
  have hlim₂ := (tendsto_rpow_mul_log_rpow hneg (1/α+(κ+1/q)/2)).const_mul K
  apply (show Tendsto _ atTop (𝓝 (0:ℝ)) by simpa only [mul_zero,add_zero] using hlim₁.add hlim₂).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hr := zero_lt_one.trans hR
  have hl := Real.log_pos hR
  let L := spatialBlockRadius d t R
  have hL : 0<L := by dsimp [L,spatialBlockRadius]; positivity
  have hpow (p : ℝ) : L^p=c^(p/2)*(log R)^(p/2) := by
    rw [show L=(c*log R)^(1/2:ℝ) from sqrt_eq_rpow _,← Real.rpow_mul (mul_nonneg hc.le hl.le),show (1/2:ℝ)*p=p/2 by ring,Real.mul_rpow hc.le hl.le]
  have he : exp (-(L^2)/(2*t)) = (R^d)⁻¹ := by
    rw [show (R^d)⁻¹=R^(-(d:ℝ)) by rw [Real.rpow_neg hr.le,Real.rpow_natCast],Real.rpow_def_of_pos hr]; congr 1
    rw [show L^2=c*log R from sq_sqrt (mul_nonneg hc.le hl.le)]; dsimp [c]; field_simp
  have hrat : A*R^d*L/R^φ = A*L*R^((d:ℝ)-φ) := by
    rw [Real.rpow_sub hr,Real.rpow_natCast]; ring
  change _ = (R^(-(d:ℝ)/α)*(log R)^(1/α))*(12*(d:ℝ)*exp (-(L^2)/(2*t))*(2*R)^d + 2^(1/q)*3^κ*M^(1/q)*L^κ*(A*R^d*L/R^φ)^(1/q))
  rw [he,mul_pow,hrat,Real.mul_rpow (mul_nonneg hA.le hL.le) (Real.rpow_nonneg hr.le _),Real.mul_rpow hA.le hL.le,← Real.rpow_mul hr.le]
  have hfac : L^κ*L^(1/q)=c^((κ+1/q)/2)*(log R)^((κ+1/q)/2) := by rw [← Real.rpow_add hL,hpow]
  have hr₁ : R^(-(d:ℝ)/α)*R^(((d:ℝ)-φ)*(1/q)) = R^(-(d:ℝ)/α+(d-φ)/q) := by rw [←Real.rpow_add hr]; congr 1; ring
  have hl₁ : (log R)^(1/α)*(log R)^((κ+1/q)/2) = (log R)^(1/α+(κ+1/q)/2) := (Real.rpow_add hl _ _).symm
  dsimp only [K]
  rw [←hr₁,←hl₁]
  linear_combination (norm := (field_simp; ring)) -((R^(-(d:ℝ)/α)*R^(((d:ℝ)-φ)*(1/q)))*((log R)^(1/α))*(2:ℝ)^(1/q)*3^κ*M^(1/q)*A^(1/q))*hfac
end StablePAM
