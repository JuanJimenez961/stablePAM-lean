/-
Poisson random measures with finite intensity.

This module constructs the law, computes its Laplace functional, and proves
that counts on disjoint measurable sets are independent Poisson variables.

Construction. For a finite intensity μ on E, the law of the Poisson random measure is

    Π_μ = Σ_{k ≥ 0} (e^{-μ(E)} / k!) · (μ^{⊗k}) ∘ (x ↦ Σ_{i<k} δ_{x_i})⁻¹ .

This is the same law as "K ~ Poisson(μ(E)), X_i i.i.d. μ/μ(E), N = Σ_{i≤K} δ_{X_i}"
(Last–Penrose, Prop. 3.5), written without dividing by μ(E). That avoids the case μ = 0
and makes the Laplace functional a one-line power-series computation.
The `bind` version is recorded as `poissonRMFinite_eq_bind`.
-/
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.CharacteristicFunction

open MeasureTheory ENNReal
open scoped NNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-! ### Finite configurations -/

/-- The counting measure `Σ_{i<k} δ_{x i}` of a finite configuration `x : Fin k → E`. -/
noncomputable def diracSum {k : ℕ} (x : Fin k → E) : Measure E :=
  ∑ i, Measure.dirac (x i)

lemma diracSum_apply {k : ℕ} (x : Fin k → E) {s : Set E} (hs : MeasurableSet s) :
    diracSum x s = ∑ i, s.indicator 1 (x i) := by
  simp [diracSum, Measure.dirac_apply' _ hs]

/-- `x ↦ Σ_{i<k} δ_{x i}` is measurable into `Measure E` (with the evaluation σ-algebra). -/
lemma measurable_diracSum (k : ℕ) : Measurable (diracSum (E := E) (k := k)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [diracSum_apply _ hs]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator hs).comp (measurable_pi_apply i)

/-! ### The law of a Poisson random measure with finite intensity -/

/-- Weight `e^{-μ(E)} / k!` of configurations with `k` points. -/
noncomputable def poissonWeight (μ : Measure E) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(μ Set.univ).toReal)) / (k.factorial : ℝ≥0∞)

/-- Law of the Poisson random measure with finite intensity `μ`, a measure on `Measure E`. -/
noncomputable def poissonRMFinite (μ : Measure E) [IsFiniteMeasure μ] :
    Measure (Measure E) :=
  Measure.sum fun k : ℕ =>
    poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum

variable (μ : Measure E) [IsFiniteMeasure μ]

/-- Mass of the `k`-point part: `e^{-μ(E)} μ(E)^k / k!`. -/
lemma poissonRMFinite_term_univ (k : ℕ) :
    (poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum) Set.univ
      = poissonWeight μ k * μ Set.univ ^ k := by
  rw [smul_apply, Measure.map_apply (measurable_diracSum k) MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The same mass written as a real number inside `ofReal`: it is exactly the Poisson
probability `e^{-c} c^k / k!` with `c = μ(E)`. -/
lemma poissonRMFinite_term_univ_eq (k : ℕ) :
    poissonWeight μ k * μ Set.univ ^ k
      = ENNReal.ofReal (Real.exp (-(μ Set.univ).toReal) * (μ Set.univ).toReal ^ k
          / (k.factorial : ℝ)) := by
  have hr : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow hr, ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_natCast,
    poissonWeight, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- Total mass one: `Σ_k e^{-c} c^k / k! = 1`, using Mathlib's `hasSum_one_poissonMeasure`. -/
instance isProbabilityMeasure_poissonRMFinite :
    IsProbabilityMeasure (poissonRMFinite μ) := by
  constructor
  have hr : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
  have h := hasSum_one_poissonMeasure (μ Set.univ).toNNReal
  simp only [ENNReal.coe_toNNReal_eq_toReal] at h
  rw [poissonRMFinite, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [poissonRMFinite_term_univ, poissonRMFinite_term_univ_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr k)) (Nat.cast_nonneg _))
      h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-! ### Helper lemmas -/

/-- Counting points as a real number: `(Σ_i δ_{x_i})(s) = Σ_i 1_s(x_i)` in `ℝ`. -/
lemma toReal_diracSum_apply {k : ℕ} (x : Fin k → E) {s : Set E} (hs : MeasurableSet s) :
    (diracSum x s).toReal = ∑ i, s.indicator (1 : E → ℝ) (x i) := by
  rw [diracSum_apply x hs, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x i ∈ s <;> simp [h]
  · intro i _
    by_cases h : x i ∈ s <;> simp [h]

/-- Exponential series with Poisson weights, real version:
`Σ_k e^{-c}/k! · b^k = e^{b - c}`. -/
lemma tsum_exp_neg_div_factorial_mul_pow (c b : ℝ) :
    ∑' k : ℕ, Real.exp (-c) / k.factorial * b ^ k = Real.exp (b - c) := by
  calc ∑' k : ℕ, Real.exp (-c) / k.factorial * b ^ k
      = Real.exp (-c) * ∑' k : ℕ, b ^ k / k.factorial := by
        rw [← tsum_mul_left]; congr 1; ext k; ring
    _ = Real.exp (-c) * Real.exp b := by
        rw [(NormedSpace.expSeries_div_hasSum_exp b).tsum_eq, Real.exp_eq_exp_ℝ]
    _ = Real.exp (b - c) := by rw [← Real.exp_add]; congr 1; ring

/-- Exponential series with Poisson weights, complex version:
`Σ_k e^{-c}/k! · z^k = e^{z - c}`. -/
lemma tsum_exp_neg_div_factorial_mul_pow_complex (c : ℝ) (z : ℂ) :
    ∑' k : ℕ, ((Real.exp (-c) / k.factorial : ℝ) : ℂ) * z ^ k = Complex.exp (z - c) := by
  calc ∑' k : ℕ, ((Real.exp (-c) / k.factorial : ℝ) : ℂ) * z ^ k
      = ((Real.exp (-c) : ℝ) : ℂ) * ∑' k : ℕ, z ^ k / k.factorial := by
        rw [← tsum_mul_left]; congr 1; ext k; push_cast; ring
    _ = ((Real.exp (-c) : ℝ) : ℂ) * Complex.exp z := by
        rw [(NormedSpace.expSeries_div_hasSum_exp z).tsum_eq, Complex.exp_eq_exp_ℂ]
    _ = Complex.exp (z - c) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

omit [IsFiniteMeasure μ] in
/-- `toReal` of the Poisson weight: `e^{-μ(E)} / k!`. -/
lemma toReal_poissonWeight (k : ℕ) :
    (poissonWeight μ k).toReal = Real.exp (-(μ Set.univ).toReal) / k.factorial := by
  rw [poissonWeight, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_natCast]

omit [MeasurableSpace E] in
/-- For pairwise disjoint sets `A i`, a point `y` lies in at most one of them, so
`exp(i Σ_i t_i 1_{A_i}(y)) = 1 + Σ_i 1_{A_i}(y) (e^{i t_i} - 1)`. -/
lemma cexp_sum_indicator {ι : Type*} [Fintype ι] {A : ι → Set E}
    (hd : Pairwise (Function.onFun Disjoint A)) (t : ι → ℝ) (y : E) :
    Complex.exp (((∑ i, (A i).indicator (1 : E → ℝ) y * t i : ℝ) : ℂ) * Complex.I)
      = 1 + ∑ i, (A i).indicator (fun _ => Complex.exp (t i * Complex.I) - 1) y := by
  classical
  by_cases h : ∃ i, y ∈ A i
  · obtain ⟨i₀, hi₀⟩ := h
    have hother : ∀ i, i ≠ i₀ → y ∉ A i := fun i hi hy =>
      Set.disjoint_left.mp (hd hi) hy hi₀
    have h1 : (∑ i, (A i).indicator (1 : E → ℝ) y * t i) = t i₀ := by
      refine (Fintype.sum_eq_single i₀ fun i hi => ?_).trans ?_
      · simp [hother i hi]
      · simp [hi₀]
    have h2 : (∑ i, (A i).indicator (fun _ => Complex.exp (t i * Complex.I) - 1) y)
        = Complex.exp (t i₀ * Complex.I) - 1 := by
      refine (Fintype.sum_eq_single i₀ fun i hi => ?_).trans ?_
      · simp [hother i hi]
      · simp [hi₀]
    rw [h1, h2]
    ring
  · push Not at h
    simp [h]

/-! ### The construction via `bind` -/

/-- The construction from the plan: `K ~ Poisson(μ(E))`, then `K` i.i.d. points from
`μ/μ(E)` (written `μ[|univ]`). -/
lemma poissonRMFinite_eq_bind (hμ : μ ≠ 0) :
    poissonRMFinite μ =
      (poissonMeasure (μ Set.univ).toNNReal).bind fun k =>
        (Measure.pi fun _ : Fin k => μ[|Set.univ]).map diracSum := by
  have hc0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
  have hcT : μ Set.univ ≠ ∞ := measure_ne_top μ _
  have : IsProbabilityMeasure (μ[|Set.univ]) := cond_isProbabilityMeasure hc0
  -- `(μ/c)^{⊗k} = c^{-k} μ^{⊗k}`
  have hpi : ∀ k : ℕ, (Measure.pi fun _ : Fin k => μ[|Set.univ])
      = ((μ Set.univ)⁻¹) ^ k • Measure.pi fun _ : Fin k => μ := by
    intro k
    refine Measure.pi_eq fun s hs => ?_
    rw [smul_apply, Measure.pi_pi, smul_eq_mul]
    simp_rw [ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ext S hS
  rw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable, poissonRMFinite,
    Measure.sum_apply _ hS, poissonMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hpi n, Measure.map_smul _ (measurable_diracSum n).aemeasurable, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [ENNReal.coe_toNNReal_eq_toReal, ← poissonRMFinite_term_univ_eq μ n, mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel hc0 hcT, one_pow, mul_one]

/-! ### Laplace functional -/

/-- **Laplace functional.** `E exp(-∫ f dN) = exp(-∫ (1 - e^{-f}) dμ)` for measurable `f ≥ 0`. -/
theorem integral_exp_neg_poissonRMFinite {f : E → ℝ} (hf : Measurable f) (hf0 : 0 ≤ f) :
    ∫ m, Real.exp (-∫ x, f x ∂m) ∂(poissonRMFinite μ)
      = Real.exp (-∫ x, (1 - Real.exp (-f x)) ∂μ) := by
  -- `∫ f dm` as a function of `m` is measurable: write it through `∫⁻`
  have hint_eq : ∀ m : Measure E, ∫ x, f x ∂m = (∫⁻ x, ENNReal.ofReal (f x) ∂m).toReal :=
    fun m => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
  have hG : Measurable fun m : Measure E => Real.exp (-∫ x, f x ∂m) := by
    simp_rw [hint_eq]
    exact ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.neg).exp
  have hGint : Integrable (fun m : Measure E => Real.exp (-∫ x, f x ∂m)) (poissonRMFinite μ) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf0))
  have hb_int : Integrable (fun y => Real.exp (-f y)) μ := by
    refine Integrable.of_bound (hf.neg.exp).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 y))
  -- on a configuration: `exp(-∫ f d(Σ δ_{x_l})) = ∏_l exp(-f(x_l))`
  have hdirac : ∀ a : E, ∫ y, f y ∂(Measure.dirac a) = f a :=
    fun a => integral_dirac' f a hf.stronglyMeasurable
  have hconf : ∀ (k : ℕ) (x : Fin k → E),
      Real.exp (-∫ y, f y ∂(diracSum x)) = ∏ l, Real.exp (-f (x l)) := by
    intro k x
    rw [diracSum, integral_finsetSum_measure]
    · simp_rw [hdirac]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    · intro l _
      exact integrable_dirac' hf.stronglyMeasurable eNorm_lt_top
  -- the `k`-point part: Fubini on `μ^{⊗k}`
  have hterm : ∀ k : ℕ, ∫ m, Real.exp (-∫ x, f x ∂m)
        ∂(poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum)
      = Real.exp (-(μ Set.univ).toReal) / k.factorial * (∫ y, Real.exp (-f y) ∂μ) ^ k := by
    intro k
    rw [integral_smul_measure,
      integral_map (measurable_diracSum k).aemeasurable hG.aestronglyMeasurable,
      toReal_poissonWeight, smul_eq_mul]
    simp_rw [hconf]
    rw [integral_fintype_prod_eq_pow (fun y : E => Real.exp (-f y)), Fintype.card_fin]
  have hsum : poissonRMFinite μ = Measure.sum fun k : ℕ =>
      poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum := rfl
  rw [hsum] at hGint ⊢
  rw [integral_sum_measure hGint]
  simp_rw [hterm]
  rw [tsum_exp_neg_div_factorial_mul_pow]
  congr 1
  rw [integral_sub (integrable_const 1) hb_int, integral_const, measureReal_def, smul_eq_mul,
    mul_one]
  ring

/-! ### Characteristic functional on disjoint sets -/

/-- **Joint characteristic function of the counts.** For pairwise disjoint measurable `A i`,
`E exp(i Σ_i t_i N(A_i)) = exp(Σ_i μ(A_i) (e^{i t_i} - 1))`. -/
theorem integral_cexp_poissonRMFinite {ι : Type*} [Fintype ι] {A : ι → Set E}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (t : ι → ℝ) :
    ∫ m, Complex.exp (((∑ i, (m (A i)).toReal * t i : ℝ) : ℂ) * Complex.I) ∂(poissonRMFinite μ)
      = Complex.exp (∑ i, ((μ (A i)).toReal : ℂ) * (Complex.exp (t i * Complex.I) - 1)) := by
  have hG : Measurable fun m : Measure E =>
      Complex.exp (((∑ i, (m (A i)).toReal * t i : ℝ) : ℂ) * Complex.I) := by
    have h1 : Measurable fun m : Measure E => ∑ i, (m (A i)).toReal * t i :=
      Finset.measurable_sum _ fun i _ =>
        ((Measure.measurable_coe (hA i)).ennreal_toReal).mul_const _
    exact ((Complex.measurable_ofReal.comp h1).mul_const Complex.I).cexp
  have hGint : Integrable (fun m : Measure E =>
      Complex.exp (((∑ i, (m (A i)).toReal * t i : ℝ) : ℂ) * Complex.I)) (poissonRMFinite μ) :=
    Integrable.of_bound hG.aestronglyMeasurable 1
      (ae_of_all _ fun m => (Complex.norm_exp_ofReal_mul_I _).le)
  -- on a configuration the integrand factorizes over the points
  have hconf : ∀ (k : ℕ) (x : Fin k → E),
      Complex.exp (((∑ i, (diracSum x (A i)).toReal * t i : ℝ) : ℂ) * Complex.I)
        = ∏ l, Complex.exp (((∑ i, (A i).indicator (1 : E → ℝ) (x l) * t i : ℝ) : ℂ)
            * Complex.I) := by
    intro k x
    have hx : ∀ i, (diracSum x (A i)).toReal = ∑ l, (A i).indicator (1 : E → ℝ) (x l) :=
      fun i => toReal_diracSum_apply x (hA i)
    simp_rw [hx, Finset.sum_mul]
    rw [Finset.sum_comm, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  -- one point: `∫ exp(i Σ t_i 1_{A_i}) dμ = μ(E) + Σ_i μ(A_i) (e^{i t_i} - 1)`
  have hi : ∀ i, Integrable ((A i).indicator fun _ : E => Complex.exp (t i * Complex.I) - 1) μ :=
    fun i => (integrable_const _).indicator (hA i)
  have hind : ∀ i, ∫ y, (A i).indicator (fun _ : E => Complex.exp (t i * Complex.I) - 1) y ∂μ
      = μ.real (A i) • (Complex.exp (t i * Complex.I) - 1) :=
    fun i => integral_indicator_const _ (hA i)
  have hz : ∫ y, Complex.exp (((∑ i, (A i).indicator (1 : E → ℝ) y * t i : ℝ) : ℂ) * Complex.I) ∂μ
      = ((μ Set.univ).toReal : ℂ)
          + ∑ i, ((μ (A i)).toReal : ℂ) * (Complex.exp (t i * Complex.I) - 1) := by
    simp_rw [cexp_sum_indicator hd t]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
      integral_const, integral_finsetSum _ fun i _ => hi i]
    simp_rw [hind]
    simp only [measureReal_def, Complex.real_smul, mul_one]
  -- the `k`-point part
  have hterm : ∀ k : ℕ, ∫ m, Complex.exp (((∑ i, (m (A i)).toReal * t i : ℝ) : ℂ) * Complex.I)
        ∂(poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum)
      = ((Real.exp (-(μ Set.univ).toReal) / k.factorial : ℝ) : ℂ)
          * (((μ Set.univ).toReal : ℂ)
              + ∑ i, ((μ (A i)).toReal : ℂ) * (Complex.exp (t i * Complex.I) - 1)) ^ k := by
    intro k
    rw [integral_smul_measure,
      integral_map (measurable_diracSum k).aemeasurable hG.aestronglyMeasurable,
      toReal_poissonWeight, Complex.real_smul]
    simp_rw [hconf]
    rw [integral_fintype_prod_eq_pow (fun y : E =>
        Complex.exp (((∑ i, (A i).indicator (1 : E → ℝ) y * t i : ℝ) : ℂ) * Complex.I)),
      Fintype.card_fin, hz]
  have hsum : poissonRMFinite μ = Measure.sum fun k : ℕ =>
      poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum := rfl
  rw [hsum] at hGint ⊢
  rw [integral_sum_measure hGint]
  simp_rw [hterm]
  rw [tsum_exp_neg_div_factorial_mul_pow_complex]
  congr 1
  ring

/-- Characteristic function of a single count: `N(A)` has the characteristic function of
Poisson(`μ(A)`). -/
lemma charFun_map_toReal_eval {A : Set E} (hA : MeasurableSet A) (s : ℝ) :
    charFun ((poissonRMFinite μ).map fun m => (m A).toReal) s
      = Complex.exp ((μ A).toReal * (Complex.exp (s * Complex.I) - 1)) := by
  have h := integral_cexp_poissonRMFinite μ (ι := Unit) (A := fun _ => A) (fun _ => hA)
    Subsingleton.pairwise (fun _ => s)
  simp only [Fintype.sum_unique] at h
  rw [charFun_apply, integral_map ((Measure.measurable_coe hA).ennreal_toReal).aemeasurable
    (by fun_prop)]
  simp only [Real.inner_apply]
  exact h

/-- Almost surely `N(A)` is finite: `N(A) = ofReal (N(A).toReal)`. -/
lemma ae_eval_eq_ofReal_toReal {A : Set E} (hA : MeasurableSet A) :
    (fun m : Measure E => m A) =ᵐ[poissonRMFinite μ] fun m => ENNReal.ofReal (m A).toReal := by
  have hmA : Measurable fun m : Measure E => m A := Measure.measurable_coe hA
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {m : Measure E | ¬ m A = ENNReal.ofReal (m A).toReal}
      = (fun m : Measure E => m A) ⁻¹' {∞} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      exact h (ENNReal.ofReal_toReal hne).symm
    · intro h hm
      rw [h] at hm
      simp at hm
  rw [hset, poissonRMFinite, Measure.sum_apply _ (hmA (measurableSet_singleton _))]
  refine tsum_eq_zero_iff.mpr fun k => ?_
  have hempty : diracSum ⁻¹' ((fun m : Measure E => m A) ⁻¹' {∞}) = (∅ : Set (Fin k → E)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rw [diracSum_apply x hA]
    exact ENNReal.sum_ne_top.mpr fun l _ => by
      by_cases h : x l ∈ A <;> simp [h]
  rw [smul_apply, Measure.map_apply (measurable_diracSum k) (hmA (measurableSet_singleton _)),
    hempty, measure_empty, smul_eq_mul, mul_zero]

/-! ### Poisson counts and independence -/

/-- **One-dimensional marginals.** `N(A) ~ Poisson(μ(A))`. -/
theorem map_eval_poissonRMFinite {A : Set E} (hA : MeasurableSet A) :
    (poissonRMFinite μ).map (fun m => m A)
      = (poissonMeasure (μ A).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by
  have hmA : Measurable fun m : Measure E => m A := Measure.measurable_coe hA
  -- the real-valued count has the Poisson law: compare characteristic functions
  have hreal : (poissonRMFinite μ).map (fun m => (m A).toReal)
      = (poissonMeasure (μ A).toNNReal).map (Nat.cast : ℕ → ℝ) := by
    apply Measure.ext_of_charFun
    funext s
    rw [charFun_map_toReal_eval μ hA, charFun_map_cast_poissonMeasure]
    rfl
  calc (poissonRMFinite μ).map (fun m => m A)
      = (poissonRMFinite μ).map (fun m => ENNReal.ofReal (m A).toReal) :=
        Measure.map_congr (ae_eval_eq_ofReal_toReal μ hA)
    _ = ((poissonRMFinite μ).map (fun m => (m A).toReal)).map ENNReal.ofReal :=
        (Measure.map_map ENNReal.measurable_ofReal hmA.ennreal_toReal).symm
    _ = ((poissonMeasure (μ A).toNNReal).map (Nat.cast : ℕ → ℝ)).map ENNReal.ofReal := by
        rw [hreal]
    _ = (poissonMeasure (μ A).toNNReal).map (ENNReal.ofReal ∘ (Nat.cast : ℕ → ℝ)) :=
        Measure.map_map ENNReal.measurable_ofReal measurable_from_nat
    _ = (poissonMeasure (μ A).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by
        congr 1
        funext n
        simp

/-- **Independence over disjoint sets.** -/
theorem iIndepFun_eval_poissonRMFinite {n : ℕ} {A : Fin n → Set E}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun i (m : Measure E) => m (A i)) (poissonRMFinite μ) := by
  have hX : ∀ i, Measurable fun m : Measure E => (m (A i)).toReal :=
    fun i => (Measure.measurable_coe (hA i)).ennreal_toReal
  have hmarg : ∀ i (s : ℝ), charFun ((poissonRMFinite μ).map fun m => (m (A i)).toReal) s
      = Complex.exp ((μ (A i)).toReal * (Complex.exp (s * Complex.I) - 1)) :=
    fun i s => charFun_map_toReal_eval μ (hA i) s
  -- the real-valued counts are independent: joint characteristic function factorizes
  have hreal : iIndepFun (fun i (m : Measure E) => (m (A i)).toReal) (poissonRMFinite μ) := by
    rw [iIndepFun_iff_charFun_pi fun i => (hX i).aemeasurable]
    intro t
    have hmeas : Measurable fun m : Measure E => WithLp.toLp 2 fun i => (m (A i)).toReal :=
      (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval hX)
    rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
    simp only [PiLp.inner_apply, Real.inner_apply, hmarg]
    rw [integral_cexp_poissonRMFinite μ hA hdisj (fun i => t i), Complex.exp_sum]
  -- back to `ℝ≥0∞`: `N(A_i) = ofReal (N(A_i).toReal)` almost surely
  exact (hreal.comp (fun _ => ENNReal.ofReal) (fun _ => ENNReal.measurable_ofReal)).congr
    (fun i => (ae_eval_eq_ofReal_toReal μ (hA i)).symm)

end ProbabilityTheory

#print axioms ProbabilityTheory.isProbabilityMeasure_poissonRMFinite
#print axioms ProbabilityTheory.poissonRMFinite_eq_bind
#print axioms ProbabilityTheory.integral_exp_neg_poissonRMFinite
#print axioms ProbabilityTheory.map_eval_poissonRMFinite
#print axioms ProbabilityTheory.iIndepFun_eval_poissonRMFinite
