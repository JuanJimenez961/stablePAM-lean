import StablePAM.Moments.SmallMarkBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Exact Gaussian and beta convolution constants for the p-moment of each point-source chaos. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ}

noncomputable def heatChaosGamma (d : ℕ) (p : ℝ) := 1-(d:ℝ)*(p-1)/2
noncomputable def heatChaosHp (d : ℕ) (p : ℝ) :=
  p^(-(d:ℝ)/2) * (2*Real.pi)^(-(d:ℝ)*(p-1)/2)

theorem real_unit_beta_integral {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    (∫ x in (0:ℝ)..1, x^(u-1)*(1-x)^(v-1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u+v) := by
  apply Complex.ofReal_injective
  calc
    _ = Complex.betaIntegral u v := by
      rw [← intervalIntegral.integral_ofReal,Complex.betaIntegral]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      dsimp only
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
      push_cast
      <;> rfl
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, ← Complex.Gamma_ofReal]

theorem real_scaled_beta_integral {u v s t : ℝ} (hu : 0<u) (hv : 0<v) (hst : s<t) :
    (∫ r in s..t,(r-s)^(u-1)*(t-r)^(v-1)) =
      (t-s)^(u+v-1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u+v)) := by
  let D := t-s
  have hD : 0 < D := sub_pos.mpr hst
  let F := fun r : ℝ => (r-s)^(u-1)*(t-r)^(v-1)
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) F D s
  rw [mul_zero,zero_add,mul_one,show D+s=t by dsimp [D]; ring,smul_eq_mul] at hsub
  calc
    _ = D * ∫ x in (0:ℝ)..1, F (D*x+s) := hsub.symm
    _ = D * ∫ x in (0:ℝ)..1, D^(u+v-2) * (x^(u-1)*(1-x)^(v-1)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      dsimp [F]
      rw [add_sub_cancel_right,show t-(D*x+s)= D*(1-x) by dsimp [D]; ring,
        Real.mul_rpow hD.le hx.1,Real.mul_rpow hD.le (sub_nonneg.mpr hx.2),
        show u+v-2=(u-1)+(v-1) by ring,Real.rpow_add hD]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,real_unit_beta_integral hu hv,← mul_assoc,
        show D*D^(u+v-2)=D^(u+v-1) by
          rw [show u+v-1=1+(u+v-2) by ring,Real.rpow_add hD,Real.rpow_one]]

private lemma heat_eq_prefactor {t : ℝ} (ht : 0<t) (x y : Fin d → ℝ) :
    heat t x y = ENNReal.ofReal (((2*Real.pi*t)^(-(d:ℝ)/2)) *
      Real.exp (-(∑ i,(x i-y i)^2)/(2*t))) := by
  rw [heat_eq]
  congr 2
  have hs : 0 < 2*Real.pi*t := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le,← Real.rpow_mul_natCast hs.le]
  congr 1
  ring

theorem heat_rpow_eq_rescaled {p t : ℝ} (hp : 0<p) (ht : 0<t) (x y : Fin d → ℝ) :
    heat t x y ^ p = ENNReal.ofReal (heatChaosHp d p * t^(heatChaosGamma d p-1)) * heat (t/p) x y := by
  let a := -(d:ℝ)/2
  let b := a*(p-1)
  let S := 2*Real.pi
  have hS : 0<S := by dsimp [S]; positivity
  have hb : heatChaosGamma d p - 1 = b := by dsimp [b,a,heatChaosGamma]; ring
  have hhp : heatChaosHp d p = p^a * S^b := by
    dsimp [heatChaosHp,a,b,S]; congr 2 <;> ring
  have hc : (S*t)^(a*p) = (p^a*S^b*t^b)*(S*(t/p))^a := by
    rw [show S*(t/p)=S*t/p by ring, Real.div_rpow (mul_pos hS ht).le hp.le,
      mul_assoc (p^a),← Real.mul_rpow hS.le ht.le]
    rw [show a*p = b+a by dsimp [b]; ring,Real.rpow_add (mul_pos hS ht)]
    field_simp [(Real.rpow_pos_of_pos hp a).ne']
  rw [heat_eq_prefactor ht,heat_eq_prefactor (div_pos ht hp),ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    ← ENNReal.ofReal_mul (mul_nonneg (by rw [hhp]; positivity) (Real.rpow_nonneg ht.le _)),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,←Real.rpow_mul (mul_pos hS ht).le,← Real.exp_mul,
    hb,hhp]
  apply congrArg ENNReal.ofReal
  rw [show (2*Real.pi*t)^(-(d:ℝ)/2*p)=(S*t)^(a*p) from rfl,hc]
  have e : -(∑ i,(x i-y i)^2)/(2*t)*p = -(∑ i,(x i-y i)^2)/(2*(t/p)) := by field_simp
  rw [e]
  ring

theorem lintegral_scaled_beta {u v s t : ℝ} (hu : 0<u) (hv : 0<v) (hst : s<t) :
    (∫⁻ r in Ioo s t,ENNReal.ofReal ((r-s)^(u-1)*(t-r)^(v-1))) =
    ENNReal.ofReal ((t-s)^(u+v-1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u+v))) := by
  have H := real_scaled_beta_integral hu hv hst
  rw [intervalIntegral.integral_of_le hst.le,integral_Ioc_eq_integral_Ioo] at H
  have hpos : 0 < (t-s)^(u+v-1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u+v)) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) _) (div_pos (mul_pos (Real.Gamma_pos_of_pos hu)
      (Real.Gamma_pos_of_pos hv)) (Real.Gamma_pos_of_pos (add_pos hu hv)))
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (H.trans_ne hpos.ne')) ?_, H]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr =>
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _) (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _))

theorem heatChaosHp_pos {p : ℝ} (hp : 0<p) : 0<heatChaosHp d p :=
  mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (by positivity) _)

/-- Exact integral of the product of two heat powers, retaining the Gaussian normalization. -/
theorem heat_pow_bridge_space {p a b : ℝ} (hp : 0<p) (ha : 0<a) (hb : 0<b) (x y : Fin d → ℝ) :
    (∫⁻ w,heat a x w ^ p * heat b w y ^ p) =
      ENNReal.ofReal (heatChaosHp d p * (a*b/(a+b))^(heatChaosGamma d p-1)) * heat (a+b) x y ^p := by
  let σ := a*b/(a+b)
  let z := fun i => (b*x i+a*y i)/(a+b)
  have hσ : 0<σ := by dsimp only [σ]; positivity
  have H (w) : heat a x w ^ p * heat b w y ^ p = heat (a+b) x y ^p *
      (ENNReal.ofReal (heatChaosHp d p*σ^(heatChaosGamma d p-1))*heat (σ/p) z w) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le,heat_mul_heat ha hb,ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    congr 1
    exact (heat_rpow_eq_rescaled hp hσ w z).trans (by rw [heat_comm (σ/p) w z])
  simp_rw [H]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (show heat (a+b) x y ≠ ∞ from ENNReal.ofReal_ne_top)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heat_lintegral_eq_one (div_pos hσ hp),mul_one,mul_comm]
  
theorem heat_pow_bridge_time_convolution {s t p : ℝ} (hp : 0<p) (hγ : 0<1-(d:ℝ)*(p-1)/2)
    (hst : s<t) (n : ℕ) (x y : Fin d → ℝ) :
    (∫⁻ r in Ioo s t, ∫⁻ w, heat (t-r) x w ^p * heat (r-s) w y ^p *
      ENNReal.ofReal ((r-s)^((n:ℝ)*heatChaosGamma d p))) =
    ENNReal.ofReal (heatChaosHp d p * (t-s)^(((n:ℝ)+1)*heatChaosGamma d p) *
      (Real.Gamma (((n:ℝ)+1)*heatChaosGamma d p) * Real.Gamma (heatChaosGamma d p) /
        Real.Gamma (((n:ℝ)+2)*heatChaosGamma d p))) * heat (t-s) x y ^ p := by
  let T := t-s
  let g := heatChaosGamma d p
  let u := ((n:ℝ)+1)*g
  let C := heatChaosHp d p / T^(g-1)
  have hT : 0<T := sub_pos.mpr hst
  have hg : 0<g := hγ
  have hu : 0<u := mul_pos (by positivity) hg
  have hC : 0≤C := div_nonneg (heatChaosHp_pos hp).le (Real.rpow_pos_of_pos hT _).le
  have H (r : ℝ) (hr : r ∈ Ioo s t) :
    (∫⁻ w,heat (t-r) x w ^p * heat (r-s) w y ^p * ENNReal.ofReal ((r-s)^((n:ℝ)*g))) =
    (ENNReal.ofReal C * heat T x y ^p) * ENNReal.ofReal ((r-s)^(u-1)*(t-r)^(g-1)) := by
    have h₁ := sub_pos.mpr hr.1
    have h₂ := sub_pos.mpr hr.2
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,heat_pow_bridge_space hp h₂ h₁,
      show t-r+(r-s)=T by dsimp [T];ring]
    rw [mul_right_comm _ (heat T x y ^p),mul_right_comm _ (heat T x y ^p)]
    congr 1
    rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (mul_nonneg (heatChaosHp_pos hp).le
      (Real.rpow_nonneg (div_nonneg (mul_nonneg h₂.le h₁.le) hT.le) _))]
    apply congrArg ENNReal.ofReal
    rw [Real.div_rpow (mul_nonneg h₂.le h₁.le) hT.le, Real.mul_rpow h₂.le h₁.le,
      show u-1 = (g-1)+(n:ℝ)*g by dsimp [u];ring,Real.rpow_add h₁]
    dsimp only [C]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo H,lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (show heat T x y ≠ ∞ from ENNReal.ofReal_ne_top))),
    lintegral_scaled_beta hu hg hst,mul_right_comm _ (heat T x y ^p),← ENNReal.ofReal_mul hC]
  congr 2
  have he : u+g=((n:ℝ)+2)*g := by dsimp [u]; ring
  have hsum : u+g-1=u+(g-1) := by ring
  rw [hsum,Real.rpow_add hT,he]
  dsimp only [C,u,g,T]
  field_simp [(Real.rpow_pos_of_pos hT (g-1)).ne']

/-- The deterministic ordered heat-power integral underlying the n-th point-source chaos. -/
noncomputable def heatChaosBridge (p s : ℝ) (y : Fin d → ℝ) : ℕ → ℝ → (Fin d → ℝ) → ℝ≥0∞
  | 0, t, x => heat (t-s) x y ^p
  | n+1, t, x => ∫⁻ r in Ioo s t, ∫⁻ w, heat (t-r) x w ^p * heatChaosBridge p s y n r w

/-- Gaussian normalization, Dirichlet time integral, and all Gamma factors. -/
noncomputable def heatChaosCoefficient (d : ℕ) (p T : ℝ) (n : ℕ) : ℝ :=
  (heatChaosHp d p)^n * Real.Gamma (heatChaosGamma d p)^(n+1) /
    Real.Gamma (((n:ℝ)+1)*heatChaosGamma d p) * T^((n:ℝ)*heatChaosGamma d p)

theorem heatChaosBridge_eq {s t p : ℝ} (hp : 0<p) (hg : 0<heatChaosGamma d p)
    (hst : s<t) (n : ℕ) (x y : Fin d→ℝ) :
    heatChaosBridge p s y n t x = ENNReal.ofReal (heatChaosCoefficient d p (t-s) n) * heat (t-s) x y ^p := by
  let g := heatChaosGamma d p
  have hg0 := Real.Gamma_pos_of_pos hg
  induction n generalizing t x with
  | zero =>
    simp [heatChaosBridge,heatChaosCoefficient,div_self hg0.ne']
  | succ n ih =>
    let u := ((n:ℝ)+1)*g
    let A := (heatChaosHp d p)^n * Real.Gamma g^(n+1) / Real.Gamma u
    have hu : 0<u := mul_pos (by positivity) hg
    have hA : 0≤A := div_nonneg (mul_nonneg (pow_nonneg (heatChaosHp_pos hp).le _) (pow_nonneg hg0.le _))
      (Real.Gamma_pos_of_pos hu).le
    have H (r) (hr : r ∈ Ioo s t) :
        (∫⁻ w,heat (t-r) x w ^p * heatChaosBridge p s y n r w) =
        ENNReal.ofReal A * ∫⁻ w, heat (t-r) x w ^p * heat (r-s) w y ^p * ENNReal.ofReal ((r-s)^((n:ℝ)*g)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro w
      rw [ih hr.1,show heatChaosCoefficient d p (r-s) n=A*(r-s)^((n:ℝ)*g) from rfl, ENNReal.ofReal_mul hA]
      ac_rfl
    rw [heatChaosBridge,setLIntegral_congr_fun measurableSet_Ioo H,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      heat_pow_bridge_time_convolution hp hg hst,← mul_assoc,← ENNReal.ofReal_mul hA]
    congr 2
    dsimp only [heatChaosCoefficient,A,u,g]
    simp only [Nat.cast_succ, pow_succ (heatChaosHp d p), pow_succ (Real.Gamma (heatChaosGamma d p)) (n+1)]
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    field_simp [(Real.Gamma_pos_of_pos hu).ne'] <;> ring

/-- The constant in the p-th moment before the time factor and the endpoint heat kernel. -/
noncomputable def smallKernelChaosPowerConstant (d : ℕ) (α β p : ℝ) (n : ℕ) : ℝ :=
  (poissonMomentCost p * (α/(p-α)*β^p) * heatChaosHp d p)^n *
    Real.Gamma (heatChaosGamma d p)^(n+1) / Real.Gamma (((n:ℝ)+1)*heatChaosGamma d p)

theorem smallKernelChaosPowerConstant_zero {p : ℝ} (hg : 0<heatChaosGamma d p) (α β : ℝ) :
    smallKernelChaosPowerConstant d α β p 0 = 1 := by
  simp [smallKernelChaosPowerConstant,div_self (Real.Gamma_pos_of_pos hg).ne']

theorem smallKernelChaosPowerConstant_nonneg {α β p : ℝ} (ha : 1<α) (hp : α<p)
    (hp2 : p<2) (hβ : 0≤β) (hg : 0<heatChaosGamma d p) (n : ℕ) :
    0 ≤ smallKernelChaosPowerConstant d α β p n := by
  have hc : 0<poissonMomentCost p := by
    unfold poissonMomentCost; positivity [sub_pos.mpr hp2,sub_pos.mpr (ha.trans hp),zero_lt_one.trans (ha.trans hp)]
  have hz := heatChaosHp_pos (d := d) (zero_lt_one.trans (ha.trans hp))
  have hG := Real.Gamma_pos_of_pos hg
  have hNG := Real.Gamma_pos_of_pos (mul_pos (by positivity : 0 < (n:ℝ)+1) hg)
  unfold smallKernelChaosPowerConstant
  positivity [sub_pos.mpr hp, zero_lt_one.trans ha]

theorem smallKernelChaosPowerConstant_pos {α β p : ℝ} (ha : 1<α) (hp : α<p)
    (hp2 : p<2) (hβ : 0<β) (hg : 0<heatChaosGamma d p) (n : ℕ) :
    0 < smallKernelChaosPowerConstant d α β p n := by
  have hc : 0<poissonMomentCost p := by
    unfold poissonMomentCost; positivity [sub_pos.mpr hp2,sub_pos.mpr (ha.trans hp),zero_lt_one.trans (ha.trans hp)]
  have hz := heatChaosHp_pos (d := d) (zero_lt_one.trans (ha.trans hp))
  have hG := Real.Gamma_pos_of_pos hg
  have hNG := Real.Gamma_pos_of_pos (mul_pos (by positivity : 0 < (n:ℝ)+1) hg)
  unfold smallKernelChaosPowerConstant
  positivity [sub_pos.mpr hp,zero_lt_one.trans ha]

theorem smallKernelChaosPowerConstant_succ {α β p : ℝ} (hg : 0<heatChaosGamma d p) (n : ℕ) :
    smallKernelChaosPowerConstant d α β p (n+1) =
      poissonMomentCost p * (α/(p-α)*β^p) * smallKernelChaosPowerConstant d α β p n * heatChaosHp d p *
        (Real.Gamma (((n:ℝ)+1)*heatChaosGamma d p) * Real.Gamma (heatChaosGamma d p) /
          Real.Gamma (((n:ℝ)+2)*heatChaosGamma d p)) := by
  have hG := Real.Gamma_pos_of_pos (mul_pos (by positivity : 0 < (n:ℝ)+1) hg)
  simp only [smallKernelChaosPowerConstant,Nat.cast_succ,show (n:ℝ)+1+1=(n:ℝ)+2 by ring,pow_succ]
  field_simp [hG.ne'] <;> ring

theorem smallKernelChaosPowerConstant_beta {α β p : ℝ} (hβ : 0≤β) (n : ℕ) :
    smallKernelChaosPowerConstant d α β p n =
      β^((n:ℝ)*p) * smallKernelChaosPowerConstant d α 1 p n := by
  simp only [smallKernelChaosPowerConstant,Real.one_rpow,mul_one,show (n:ℝ)*p=p*(n:ℝ) by ring,
    Real.rpow_mul_natCast hβ, mul_pow]
  ring

end StablePAM
