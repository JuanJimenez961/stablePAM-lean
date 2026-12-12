import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The triangular-array limit of the exponentially damped lattice characteristic functions. -/
open Complex Filter Set
open scoped Topology
namespace StablePAM

noncomputable def stableLatticeStep (α : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)^(-(1/α))

theorem stableLatticeStep_pos (α : ℝ) (n : ℕ) : 0 < stableLatticeStep α n :=
  Real.rpow_pos_of_pos (by positivity) _

noncomputable def stableLatticePhi (α q h t : ℝ) : ℂ :=
  (((α*q:ℝ):ℂ) + Complex.exp (-((t*h:ℝ):ℂ)*I) *
    (1 - (q:ℂ)*Complex.exp (((t*h:ℝ):ℂ)*I)) ^ (α:ℂ)) /
    ((α*q + (1-q)^α:ℝ):ℂ)

private noncomputable def defect (t : ℝ) (z : ℂ) : ℂ := 1 - cexp (-(z^2)+(t:ℂ)*z*I)

private lemma defect_slope (t : ℝ) :
    Tendsto (fun z : ℂ => defect t z/z) (𝓝[≠] 0) (𝓝 (-(t*I))) := by
  have h : HasDerivAt (defect t) (-(t*I)) (0:ℂ) := by
    have hz := hasDerivAt_id (0:ℂ)
    simpa [defect] using! (((hz.pow 2).neg.add ((hz.const_mul (t:ℂ)).mul_const I)).cexp.const_sub 1)
  have e : slope (defect t) 0 = (fun z : ℂ => defect t z / z) := by
    funext z
    simp [slope_def_field,defect]
  rwa [← e, ← hasDerivAt_iff_tendsto_slope]

private lemma step_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (stableLatticeStep α) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private lemma step_complex {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => (stableLatticeStep α n : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
  · simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (step_zero hα)
  · change (stableLatticeStep α n : ℂ) ≠ 0
    exact_mod_cast (stableLatticeStep_pos α n).ne'

private lemma scaled_defect {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Tendsto (fun n => (defect t (stableLatticeStep α n) / (stableLatticeStep α n : ℂ))^(α:ℂ)) atTop
      (𝓝 ((-(t*I))^(α:ℂ))) := by
  exact (Complex.continuousAt_cpow_const_of_re_pos (z := -(t*I)) (Or.inl (by simp))
    (by simpa using hα)).tendsto.comp ((defect_slope t).comp (step_complex hα))

private lemma scale_cpow {h α : ℝ} (hh : 0 < h) (D : ℂ) :
    D^(α:ℂ) = ((h^α:ℝ):ℂ) * (D/(h:ℂ))^(α:ℂ) := by
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [Complex.ofReal_cpow hh.le, ← Complex.mul_cpow]
  · congr 1; field_simp
  · simp only [Complex.arg_ofReal_of_nonneg hh.le,zero_add,mem_Ioc]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

private lemma defect_as_product (t h : ℝ) :
    defect t (h:ℂ) = 1 - (Real.exp (-(h^2)):ℂ) * cexp (((t*h:ℝ):ℂ)*I) := by
  simp [defect,Complex.exp_add,Complex.ofReal_exp]

private lemma lattice_increment (α q h t : ℝ) (hα : 0 < α) (hq : 0 < q) (hq1 : q ≤ 1)
    (hh : 0 < h) (he : q = Real.exp (-(h^2))) :
    stableLatticePhi α q h t - 1 = ((h^α:ℝ):ℂ) *
      ((cexp (-((t*h:ℝ):ℂ)*I) * (defect t (h:ℂ)/(h:ℂ))^(α:ℂ) -
         (defect 0 (h:ℂ)/(h:ℂ))^(α:ℂ)) / ((α*q + (1-q)^α:ℝ):ℂ)) := by
  have hD : 0 < α*q+(1-q)^α := add_pos_of_pos_of_nonneg (mul_pos hα hq) (Real.rpow_nonneg (sub_nonneg.mpr hq1) _)
  have hc : ((α*q+(1-q)^α:ℝ):ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have e0 : defect 0 (h:ℂ) = ((1-q:ℝ):ℂ) := by simp [defect_as_product,he]
  have et : defect t (h:ℂ) = 1 - (q:ℂ)*cexp (((t*h:ℝ):ℂ)*I) := by rw [he,defect_as_product]
  have eα : (((1-q)^α:ℝ):ℂ) = ((h^α:ℝ):ℂ) * (defect 0 (h:ℂ)/(h:ℂ))^(α:ℂ) := by
    rw [Complex.ofReal_cpow (sub_nonneg.mpr hq1), ← e0, ← scale_cpow hh]
  unfold stableLatticePhi
  rw [← et,scale_cpow hh (defect t (h:ℂ))]
  field_simp [hc]
  push_cast
  rw [eα]
  ring

/-- First-order characteristic exponent of one damped lattice increment. -/
theorem stable_lattice_increment_limit {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (stableLatticePhi α (Real.exp (-(stableLatticeStep α n)^2))
      (stableLatticeStep α n) t - 1)) atTop (𝓝 ((-((t:ℂ)*I))^(α:ℂ)/(α:ℂ))) := by
  let h := stableLatticeStep α
  let q := fun n => Real.exp (-(h n)^2)
  have hh (n) : 0 < h n := stableLatticeStep_pos α n
  have hq (n) : 0 < q n := Real.exp_pos _
  have hq1 (n) : q n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hh0 : Tendsto h atTop (𝓝 0) := step_zero hα
  have hq0 : Tendsto q atTop (𝓝 1) := by simpa [q,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp (hh0.pow 2).neg)
  have he : Tendsto (fun n => cexp (-((t*h n:ℝ):ℂ)*I)) atTop (𝓝 1) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds (x := t) |>.mul hh0)
    simpa [Function.comp_def] using (Complex.continuous_exp.continuousAt.tendsto.comp (h1.neg.mul_const I))
  have hpow := scaled_defect hα t
  have hzero := scaled_defect hα 0
  have hac : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hn : Tendsto (fun n => cexp (-((t*h n:ℝ):ℂ)*I) * (defect t (h n)/(h n:ℂ))^(α:ℂ) -
      (defect 0 (h n)/(h n:ℂ))^(α:ℂ)) atTop (𝓝 ((-(t*I))^(α:ℂ))) := by
    simpa only [Complex.ofReal_zero,zero_mul,neg_zero,Complex.zero_cpow hac,one_mul,sub_zero]
      using (he.mul hpow).sub hzero
  have hd : Tendsto (fun n => ((α*q n+(1-q n)^α:ℝ):ℂ)) atTop (𝓝 (α:ℂ)) := by
    have hm := (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1:ℝ))).sub hq0)
    simpa [Function.comp_def,Real.zero_rpow hα.ne'] using Complex.continuous_ofReal.continuousAt.tendsto.comp ((hq0.const_mul α).add hm)
  have hscale (n : ℕ) : h n^α = ((n:ℝ)+1)⁻¹ := by
    dsimp [h,stableLatticeStep]
    rw [← Real.rpow_mul (by positivity),show -(1/α)*α = -1 by field_simp,Real.rpow_neg_one]
  have hs : Tendsto (fun n : ℕ => (n:ℂ) * ((h n^α:ℝ):ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def,hscale,div_eq_mul_inv] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_natCast_div_add_atTop (1:ℝ))
  have z := hs.mul (hn.div hd hac)
  rw [one_mul] at z
  apply z.congr'
  filter_upwards with n
  change (n:ℂ) * _ * _ = (n:ℂ) * (stableLatticePhi α (q n) (h n) t - 1)
  rw [lattice_increment α (q n) (h n) t hα (hq n) (hq1 n) (hh n) rfl,mul_assoc]
  rfl

/-- Characteristic function limit for the sum of n independent increments. -/
theorem stable_lattice_pow_limit {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Tendsto (fun n : ℕ => (stableLatticePhi α (Real.exp (-(stableLatticeStep α n)^2))
      (stableLatticeStep α n) t)^n) atTop (𝓝 (Complex.exp ((-((t:ℂ)*I))^(α:ℂ)/(α:ℂ)))) := by
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto (stable_lattice_increment_limit hα t)

end StablePAM
