module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Discrete approximating laws for the totally skewed stable law. -/
@[expose] public section

open MeasureTheory Set Complex

namespace StablePAM

private noncomputable def latticeWeight (α q : ℝ) (k : ℕ) : ℝ :=
  Ring.choose α k * (-q)^k + if k = 1 then α*q else 0

private lemma choose_step (α : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*Ring.choose α (n+1) = Ring.choose α n*(α-n) := by
  have h := Ring.choose_smul_choose α (n := n+1) (k := n) (Nat.le_succ n)
  simpa only [Nat.choose_succ_self_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel_left,Ring.choose_one_right] using h

private lemma latticeWeight_nonneg {α q : ℝ} (hα : 1 < α) (hα2 : α < 2) (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ latticeWeight α q k := by
  have hrec (n : ℕ) : (Ring.choose α (n+1)*(-q)^(n+1))*((n:ℝ)+1) =
      (Ring.choose α n*(-q)^n)*(((n:ℝ)-α)*q) := by
    rw [pow_succ]
    linear_combination ((-q)^n*(-q)) * choose_step α n
  have tail (n : ℕ) : 0 ≤ Ring.choose α (n+2)*(-q)^(n+2) := by
    induction n with
    | zero =>
      have h := choose_step α 1
      rw [Ring.choose_one_right] at h
      norm_num at h ⊢
      exact mul_nonneg (by nlinarith [mul_pos (by linarith : 0 < α) (sub_pos.mpr hα)]) (sq_nonneg _)
    | succ n ih =>
      apply nonneg_of_mul_nonneg_left (b := (((n+2:ℕ):ℝ)+1))
      · rw [show n+1+2 = n+2+1 by omega,hrec]
        exact mul_nonneg ih (mul_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) hq)
      · positivity
  rcases k with _|k
  · simp [latticeWeight]
  rcases k with _|k
  · simp [latticeWeight]
  · simpa [latticeWeight] using tail k

private lemma lattice_series {α q : ℝ} {z : ℂ} (hq : 0 < q) (hq1 : q < 1) (hz : ‖z‖ = 1) :
    HasSum (fun k => (latticeWeight α q k : ℂ) * z^k)
      ((1 - (q:ℂ)*z)^(α:ℂ) + (α*q:ℝ)*z) := by
  have hb : -(q:ℂ)*z ∈ Metric.eball 0 1 := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one,norm_mul,norm_neg,
      Complex.norm_real,Real.norm_of_nonneg hq.le,hz,mul_one]
    exact hq1
  have e := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α:ℂ)) |>.hasSum hb
  have hs : HasSum (fun k => (Ring.choose (α:ℂ) k)*(-(q:ℂ)*z)^k) ((1-(q:ℂ)*z)^(α:ℂ)) := by
    simpa [binomialSeries, smul_eq_mul,sub_eq_add_neg,mul_comm] using e
  apply (hs.add (hasSum_ite_eq (1:ℕ) ((α*q:ℝ)*z : ℂ))).congr_fun
  intro k
  by_cases hk : k = 1
  · subst k; simp [latticeWeight]; ring
  · simp [latticeWeight,hk,Complex.ofReal_choose]; ring

private lemma lattice_total {α q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasSum (latticeWeight α q) (α*q + (1-q)^α) := by
  have hc := lattice_series (α := α) (z := (1:ℂ)) hq hq1 (by simp)
  simp only [one_pow,mul_one] at hc
  have he : (1-(q:ℂ))^(α:ℂ) = ((1-q)^α:ℝ) :=
    by simpa only [Complex.ofReal_sub,Complex.ofReal_one] using (Complex.ofReal_cpow (sub_pos.mpr hq1).le α).symm
  rw [he] at hc
  simpa [add_comm] using Complex.reCLM.hasSum hc

/-- Shifted binomial lattice approximation with its normalized characteristic function.
The atom of index one is removed, leaving only nonnegative masses. -/
theorem exists_stable_lattice_law {α q h : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hq : 0 < q) (hq1 : q < 1) (_hh : 0 < h) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun (μ : Measure ℝ) t =
      (((α*q:ℝ):ℂ) + Complex.exp (-((t*h:ℝ):ℂ)*Complex.I) *
        (1 - (q:ℂ)*Complex.exp (((t*h:ℝ):ℂ)*Complex.I)) ^ (α:ℂ)) /
        ((α*q + (1-q)^α:ℝ):ℂ) := by
  let D := α*q+(1-q)^α
  have hD : 0 < D := add_pos (mul_pos (by linarith) hq) (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _)
  let mass := fun k => latticeWeight α q k / D
  have hm (k) : 0 ≤ mass k := div_nonneg (latticeWeight_nonneg hα hα2 hq.le k) hD.le
  have htotal : HasSum mass 1 := by
    have hs := (lattice_total (α := α) hq hq1).div_const D
    simpa only [show α*q+(1-q)^α = D from rfl,div_self hD.ne'] using hs
  let p : PMF ℕ := ⟨fun k => ENNReal.ofReal (mass k),by
    have e := ENNReal.ofReal_tsum_of_nonneg hm htotal.summable
    rw [htotal.tsum_eq,ENNReal.ofReal_one] at e
    exact e ▸ CompleteLattice.summable.hasSum⟩
  let ν : ProbabilityMeasure ℕ := ⟨p.toMeasure,inferInstance⟩
  let X := fun k : ℕ => ((k:ℝ)-1)*h
  refine ⟨ν.map X,?_⟩
  intro t
  let x : ℂ := ((t*h:ℝ):ℂ)*Complex.I
  let z := Complex.exp x
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs := ((lattice_series (α := α) hq hq1 hz).mul_left (Complex.exp (-x))).div_const (D:ℂ)
  have hpoint (k : ℕ) : Complex.exp ((t:ℂ)*(X k:ℂ)*Complex.I) = Complex.exp (-x)*z^k := by
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    simp only [X,x,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast]
    ring
  have hI : Integrable (fun k => Complex.exp ((t:ℂ)*(X k:ℂ)*Complex.I)) p.toMeasure := by
    apply Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    exact ae_of_all _ fun k => by rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [ProbabilityMeasure.toMeasure_map,charFun_apply_real,integral_map measurable_from_nat.aemeasurable
    (by fun_prop),show (ν:Measure ℕ) = p.toMeasure from rfl,PMF.integral_eq_tsum _ _ hI]
  have he : Complex.exp (-x)*z = 1 := by rw [← Complex.exp_add]; simp
  calc
    _ = (Complex.exp (-x)*((1-(q:ℂ)*z)^(α:ℂ) + ((α*q:ℝ):ℂ)*z))/(D:ℂ) := by
      apply HasSum.tsum_eq
      apply hs.congr_fun
      intro k
      change (ENNReal.ofReal (mass k)).toReal • _ = _
      rw [ENNReal.toReal_ofReal (hm k),Complex.real_smul,hpoint]
      simp only [mass,Complex.ofReal_div]
      ring
    _ = _ := by
      change _ = (((α*q:ℝ):ℂ) + Complex.exp (-((t*h:ℝ):ℂ)*Complex.I) * (1-(q:ℂ)*z)^(α:ℂ)) / (D:ℂ)
      rw [show -((t*h:ℝ):ℂ)*Complex.I = -x by simp [x]]
      rw [mul_add,show Complex.exp (-x)*(((α*q:ℝ):ℂ)*z) = ((α*q:ℝ):ℂ)*(Complex.exp (-x)*z) by ring,he]
      ring

end StablePAM
