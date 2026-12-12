/-
The Poisson random measure with finite intensity on the space of finite configurations,
and the Mecke equation.

`FinConfig E = Σ k, (Fin k → E)`: a number of points `k` and the points `x₀, …, x_{k-1}`.
Under `finConfigMeasure μ` the number of points is Poisson(`μ(E)`) and, given `k`, the points
are distributed according to `μ^{⊗k}` (not normalized: the weight is `e^{-μ(E)}/k!`).
The random measure is `finConfigKernel E ⟨k, x⟩ = Σ_{i<k} δ_{x i}`.

Main results:
* `map_finConfigMeasure`: the law of the random measure is `poissonRMFinite μ`;
* `satisfiesMecke_finConfig`: the Mecke equation (Last–Penrose, Theorem 4.1).
-/
import Mathlib.Probability.Kernel.MeasurableLIntegral
import PoissonRM.FiniteIntensity
import PoissonRM.Mecke

open MeasureTheory ENNReal
open scoped NNReal

namespace ProbabilityTheory

/-! ### Measurability on sigma types -/

section Sigma

variable {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {γ : Type*}
  [MeasurableSpace γ]

lemma measurable_sigmaMk (i : ι) : Measurable (Sigma.mk i : β i → Sigma β) :=
  measurable_iff_le_map.mpr (iInf_le _ i)

lemma measurable_of_sigma {f : Sigma β → γ} (h : ∀ i, Measurable fun b : β i => f ⟨i, b⟩) :
    Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun i => h i hs

end Sigma

variable {E : Type*} [MeasurableSpace E]

/-- Finite configurations of points of `E`: the number of points and the points. -/
abbrev FinConfig (E : Type*) := Σ k : ℕ, (Fin k → E)

/-! ### The random measure -/

/-- The counting measure `Σ_{i<k} δ_{x i}` of the configuration `⟨k, x⟩`, as a kernel. -/
noncomputable def finConfigKernel (E : Type*) [MeasurableSpace E] : Kernel (FinConfig E) E where
  toFun ω := diracSum ω.2
  measurable' := measurable_of_sigma fun k => measurable_diracSum k

@[simp]
lemma finConfigKernel_apply (ω : FinConfig E) : finConfigKernel E ω = diracSum ω.2 := rfl

/-- The restriction of `finConfigKernel` to the configurations with exactly `k` points. -/
noncomputable def finConfigKernelPart (E : Type*) [MeasurableSpace E] (k : ℕ) :
    Kernel (FinConfig E) E where
  toFun ω := if ω.1 = k then diracSum ω.2 else 0
  measurable' := measurable_of_sigma fun j => by
    by_cases h : j = k
    · subst h
      simpa using measurable_diracSum j
    · simp [h]

lemma finConfigKernelPart_apply (k : ℕ) (ω : FinConfig E) :
    finConfigKernelPart E k ω = if ω.1 = k then diracSum ω.2 else 0 := rfl

instance (k : ℕ) : IsFiniteKernel (finConfigKernelPart E k) :=
  ⟨⟨k, ENNReal.natCast_lt_top k, fun ω => by
    rw [finConfigKernelPart_apply]
    split_ifs with h
    · rw [diracSum_apply _ MeasurableSet.univ]
      simp [h]
    · simp⟩⟩

lemma finConfigKernel_eq_sum : finConfigKernel E = Kernel.sum (finConfigKernelPart E) := by
  refine Kernel.ext fun ω => Measure.ext fun s hs => ?_
  rw [Kernel.sum_apply' _ _ hs, tsum_eq_single ω.1]
  · simp [finConfigKernelPart_apply]
  · intro k hk
    simp [finConfigKernelPart_apply, hk.symm]

instance : IsSFiniteKernel (finConfigKernel E) := by
  rw [finConfigKernel_eq_sum]
  infer_instance

/-! ### The law -/

/-- Law of the finite configuration: `k` points with weight `e^{-μ(E)}/k!`, placed according
to `μ^{⊗k}`. -/
noncomputable def finConfigMeasure (μ : Measure E) : Measure (FinConfig E) :=
  Measure.sum fun k : ℕ => poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map (Sigma.mk k)

lemma lintegral_finConfigMeasure (μ : Measure E) {f : FinConfig E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(finConfigMeasure μ)
      = ∑' k, poissonWeight μ k * ∫⁻ x, f ⟨k, x⟩ ∂(Measure.pi fun _ : Fin k => μ) := by
  rw [finConfigMeasure, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_map hf (measurable_sigmaMk k), smul_eq_mul]

variable (μ : Measure E) [IsFiniteMeasure μ]

/-- The law of the random measure `finConfigKernel` under `finConfigMeasure μ` is
`poissonRMFinite μ`. -/
theorem map_finConfigMeasure :
    (finConfigMeasure μ).map (fun ω => finConfigKernel E ω) = poissonRMFinite μ := by
  have hN : Measurable fun ω : FinConfig E => finConfigKernel E ω :=
    (finConfigKernel E).measurable
  ext S hS
  rw [Measure.map_apply hN hS, finConfigMeasure, poissonRMFinite,
    Measure.sum_apply _ (hN hS), Measure.sum_apply _ hS]
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_apply,
    Measure.map_apply (measurable_sigmaMk k) (hN hS),
    Measure.map_apply (measurable_diracSum k) hS]
  rfl

instance isProbabilityMeasure_finConfigMeasure : IsProbabilityMeasure (finConfigMeasure μ) := by
  constructor
  have h : (finConfigMeasure μ).map (fun ω => finConfigKernel E ω) Set.univ = 1 := by
    rw [map_finConfigMeasure μ]
    exact measure_univ
  rwa [Measure.map_apply (finConfigKernel E).measurable MeasurableSet.univ,
    Set.preimage_univ] at h

/-! ### The Mecke equation -/

omit [IsFiniteMeasure μ] in
lemma poissonWeight_succ (k : ℕ) :
    poissonWeight μ (k + 1) * ((k + 1 : ℕ) : ℝ≥0∞) = poissonWeight μ k := by
  have hc0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hct : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [poissonWeight, poissonWeight, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), mul_assoc, mul_assoc,
    mul_comm ((k.factorial : ℝ≥0∞)⁻¹), ← mul_assoc (((k + 1 : ℕ) : ℝ≥0∞)⁻¹),
    ENNReal.inv_mul_cancel hc0 hct, one_mul]

lemma diracSum_succAbove {k : ℕ} (i : Fin (k + 1)) (x : Fin (k + 1) → E) :
    diracSum x = diracSum (fun j => x (i.succAbove j)) + Measure.dirac (x i) := by
  simp only [diracSum]
  rw [Fin.sum_univ_succAbove _ i, add_comm]

/-- **Mecke equation** for the Poisson random measure with finite intensity `μ`. -/
theorem satisfiesMecke_finConfig :
    SatisfiesMecke (finConfigKernel E) (finConfigMeasure μ) μ := by
  refine ⟨fun F hF1 hF2 => ?_⟩
  have hG : Measurable fun ω : FinConfig E =>
      ∫⁻ p, F p (finConfigKernel E ω) ∂(finConfigKernel E ω) :=
    Measurable.lintegral_kernel_prod_right' (κ := finConfigKernel E)
      (f := fun v : FinConfig E × E => F v.2 (finConfigKernel E v.1)) (hF1.comp measurable_swap)
  have hR : ∀ p, Measurable fun ω : FinConfig E =>
      F p (finConfigKernel E ω + Measure.dirac p) := by
    intro p
    have h := hF2.comp (measurable_const.prodMk measurable_id :
      Measurable fun ω : FinConfig E => (p, ω))
    exact h
  have hI : ∀ k, Measurable fun p : E => ∫⁻ x : Fin k → E,
      F p (diracSum x + Measure.dirac p) ∂(Measure.pi fun _ : Fin k => μ) := by
    intro k
    have h2 := hF2.comp (measurable_fst.prodMk ((measurable_sigmaMk k).comp measurable_snd) :
      Measurable fun u : E × (Fin k → E) => (u.1, (⟨k, u.2⟩ : FinConfig E)))
    exact Measurable.lintegral_prod_right'
      (f := fun u : E × (Fin k → E) => F u.1 (diracSum u.2 + Measure.dirac u.1)) h2
  rw [lintegral_finConfigMeasure μ hG]
  simp_rw [lintegral_finConfigMeasure μ (hR _)]
  simp only [finConfigKernel_apply]
  rw [lintegral_tsum fun k => ((hI k).const_mul _).aemeasurable]
  simp_rw [lintegral_const_mul _ (hI _)]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ x : Fin 0 → E, ∫⁻ p, F p (diracSum x) ∂(diracSum x)
      ∂(Measure.pi fun _ : Fin 0 => μ) = 0 := by
    simp [diracSum]
  rw [h0, mul_zero, zero_add]
  refine tsum_congr fun k => ?_
  have hsec : ∀ x : Fin (k + 1) → E, Measurable fun p : E => F p (diracSum x) := by
    intro x
    have h := hF1.comp (measurable_id.prodMk measurable_const :
      Measurable fun p : E => (p, (⟨k + 1, x⟩ : FinConfig E)))
    exact h
  have hinner : ∀ x : Fin (k + 1) → E,
      ∫⁻ p, F p (diracSum x) ∂(diracSum x) = ∑ i, F (x i) (diracSum x) := by
    intro x
    change ∫⁻ p, F p (diracSum x) ∂(∑ i, Measure.dirac (x i)) = _
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_dirac' _ (hsec x)
  simp_rw [hinner]
  have hmi : ∀ i : Fin (k + 1), Measurable fun x : Fin (k + 1) → E => F (x i) (diracSum x) := by
    intro i
    have h := hF1.comp ((measurable_pi_apply i).prodMk (measurable_sigmaMk (k + 1)) :
      Measurable fun x : Fin (k + 1) → E => (x i, (⟨k + 1, x⟩ : FinConfig E)))
    exact h
  rw [lintegral_finsetSum _ fun i _ => hmi i]
  have hterm : ∀ i : Fin (k + 1),
      ∫⁻ x, F (x i) (diracSum x) ∂(Measure.pi fun _ : Fin (k + 1) => μ)
        = ∫⁻ p, ∫⁻ y : Fin k → E, F p (diracSum y + Measure.dirac p)
            ∂(Measure.pi fun _ : Fin k => μ) ∂μ := by
    intro i
    have h2 := hF2.comp (measurable_fst.prodMk ((measurable_sigmaMk k).comp measurable_snd) :
      Measurable fun u : E × (Fin k → E) => (u.1, (⟨k, u.2⟩ : FinConfig E)))
    have h2' : Measurable fun u : E × (Fin k → E) => F u.1 (diracSum u.2 + Measure.dirac u.1) :=
      h2
    rw [← lintegral_prod _ h2'.aemeasurable,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) i).lintegral_map_equiv
        (fun u : E × (Fin k → E) => F u.1 (diracSum u.2 + Measure.dirac u.1))
        (MeasurableEquiv.piFinSuccAbove (fun _ => E) i)]
    refine lintegral_congr fun x => ?_
    rw [diracSum_succAbove i x]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    poissonWeight_succ]

end ProbabilityTheory

#print axioms ProbabilityTheory.satisfiesMecke_finConfig
#print axioms ProbabilityTheory.map_finConfigMeasure
