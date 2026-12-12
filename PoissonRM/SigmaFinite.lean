/-
The Poisson random measure with s-finite intensity, and the Mecke equation.

If `μ = Σ_n μ_n` with finite measures `μ_n`, a Poisson random measure with intensity `μ` is the
sum of independent Poisson random measures with intensities `μ_n`
(Last–Penrose, Theorem 3.6).  The sample space is `ℕ → FinConfig S` with the product of the
laws `finConfigMeasure (μ_n)`, and the random measure is `ω ↦ Σ_n Σ_{i<k_n} δ_{x_{n,i}}`.

Main result: `satisfiesMecke_seqConfig`, the Mecke equation with intensity `Measure.sum μs`,
and `exists_satisfiesMecke`: every s-finite measure is the intensity of a random measure
that satisfies the Mecke equation.
-/
import PoissonRM.InfinitePi
import PoissonRM.FiniteConfig

open MeasureTheory ENNReal Function

namespace ProbabilityTheory

variable {S : Type*} [MeasurableSpace S]

/-- Sample space: a sequence of finite configurations. -/
abbrev SeqConfig (S : Type*) := ℕ → FinConfig S

/-- The sum of the counting measures of the configurations `ω 0, ω 1, …`, as a kernel. -/
noncomputable def seqConfigKernel (S : Type*) [MeasurableSpace S] : Kernel (SeqConfig S) S :=
  Kernel.sum fun n =>
    (finConfigKernel S).comap (fun ω : SeqConfig S => ω n) (measurable_pi_apply n)

instance : IsSFiniteKernel (seqConfigKernel S) := by
  unfold seqConfigKernel
  infer_instance

lemma seqConfigKernel_apply (ω : SeqConfig S) :
    seqConfigKernel S ω = Measure.sum fun n => finConfigKernel S (ω n) := rfl

/-- The counting measure of all configurations except the `n`-th one. -/
noncomputable def restMeasure (n : ℕ) (ω : SeqConfig S) : Measure S :=
  Measure.sum fun j => if j = n then 0 else finConfigKernel S (ω j)

lemma seqConfigKernel_update (n : ℕ) (ω : SeqConfig S) (a : FinConfig S) :
    seqConfigKernel S (update ω n a) = finConfigKernel S a + restMeasure n ω := by
  ext s hs
  rw [seqConfigKernel_apply, add_apply, restMeasure, Measure.sum_apply _ hs,
    Measure.sum_apply _ hs, tsum_eq_add_tsum_ite n, update_self]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hj : j = n
  · simp [hj]
  · simp [hj]

variable (μs : ℕ → Measure S) [∀ n, IsFiniteMeasure (μs n)]

/-- The product of the laws `finConfigMeasure (μs n)`. -/
noncomputable def seqConfigMeasure : Measure (SeqConfig S) :=
  Measure.infinitePi fun n => finConfigMeasure (μs n)

instance : IsProbabilityMeasure (seqConfigMeasure μs) := by
  unfold seqConfigMeasure
  infer_instance

lemma lintegral_update_seqConfigMeasure (n : ℕ) {H : SeqConfig S → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H ω ∂(seqConfigMeasure μs)
      = ∫⁻ ω, ∫⁻ a, H (update ω n a) ∂(finConfigMeasure (μs n)) ∂(seqConfigMeasure μs) :=
  lintegral_infinitePi_update (fun n => finConfigMeasure (μs n)) n hH

/-- **Mecke equation** for the Poisson random measure with intensity `Σ_n μs n`. -/
theorem satisfiesMecke_seqConfig :
    SatisfiesMecke (seqConfigKernel S) (seqConfigMeasure μs) (Measure.sum μs) := by
  refine ⟨fun F hF1 hF2 => ?_⟩
  have hH : ∀ n, Measurable fun ω : SeqConfig S =>
      ∫⁻ p, F p (seqConfigKernel S ω) ∂(finConfigKernel S (ω n)) := fun n =>
    Measurable.lintegral_kernel_prod_right'
      (κ := (finConfigKernel S).comap (fun ω : SeqConfig S => ω n) (measurable_pi_apply n))
      (f := fun v : SeqConfig S × S => F v.2 (seqConfigKernel S v.1)) (hF1.comp measurable_swap)
  have claim : ∀ n, ∫⁻ ω, ∫⁻ p, F p (seqConfigKernel S ω) ∂(finConfigKernel S (ω n))
        ∂(seqConfigMeasure μs)
      = ∫⁻ p, ∫⁻ ω, F p (seqConfigKernel S ω + Measure.dirac p) ∂(seqConfigMeasure μs)
        ∂(μs n) := by
    intro n
    rw [lintegral_update_seqConfigMeasure μs n (hH n)]
    have inner : ∀ ω : SeqConfig S,
        ∫⁻ a, ∫⁻ p, F p (seqConfigKernel S (update ω n a))
            ∂(finConfigKernel S (update ω n a n)) ∂(finConfigMeasure (μs n))
          = ∫⁻ p, ∫⁻ a, F p (seqConfigKernel S (update ω n a) + Measure.dirac p)
            ∂(finConfigMeasure (μs n)) ∂(μs n) := by
      intro ω
      have hupd : Measurable fun u : S × FinConfig S => (u.1, update ω n u.2) :=
        measurable_fst.prodMk ((measurable_update ω).comp measurable_snd)
      have h1 : Measurable fun u : S × FinConfig S =>
          F u.1 (finConfigKernel S u.2 + restMeasure n ω) := by
        have h := hF1.comp hupd
        simp only [Function.comp_def, seqConfigKernel_update] at h
        exact h
      have h2 : Measurable fun u : S × FinConfig S =>
          F u.1 (finConfigKernel S u.2 + Measure.dirac u.1 + restMeasure n ω) := by
        have h := hF2.comp hupd
        simp only [Function.comp_def, seqConfigKernel_update] at h
        have e : (fun u : S × FinConfig S =>
            F u.1 (finConfigKernel S u.2 + Measure.dirac u.1 + restMeasure n ω))
            = fun u => F u.1 (finConfigKernel S u.2 + restMeasure n ω + Measure.dirac u.1) :=
          funext fun u => by rw [add_right_comm]
        rw [e]
        exact h
      have hm := (satisfiesMecke_finConfig (μs n)).mecke
        (fun p m => F p (m + restMeasure n ω)) h1 h2
      simp_rw [update_self, seqConfigKernel_update]
      rw [hm]
      refine lintegral_congr fun p => lintegral_congr fun a => ?_
      rw [add_right_comm]
    simp_rw [inner]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      have hp : Measurable fun ω : SeqConfig S => F p (seqConfigKernel S ω + Measure.dirac p) := by
        have h := hF2.comp (measurable_const.prodMk measurable_id :
          Measurable fun ω : SeqConfig S => (p, ω))
        exact h
      rw [lintegral_update_seqConfigMeasure μs n hp]
    · refine Measurable.aemeasurable ?_
      have h := hF2.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) :
        Measurable fun v : (SeqConfig S × S) × FinConfig S => (v.1.2, update v.1.1 n v.2))
      exact Measurable.lintegral_prod_right'
        (f := fun v : (SeqConfig S × S) × FinConfig S =>
          F v.1.2 (seqConfigKernel S (update v.1.1 n v.2) + Measure.dirac v.1.2)) h
  have hsum : ∀ ω : SeqConfig S, ∫⁻ p, F p (seqConfigKernel S ω) ∂(seqConfigKernel S ω)
      = ∑' n, ∫⁻ p, F p (seqConfigKernel S ω) ∂(finConfigKernel S (ω n)) := fun ω =>
    lintegral_sum_measure (fun p => F p (seqConfigKernel S ω)) fun n => finConfigKernel S (ω n)
  simp_rw [hsum]
  rw [lintegral_tsum fun n => (hH n).aemeasurable, lintegral_sum_measure]
  exact tsum_congr claim

/-- For an s-finite measure `μ`, the random measure `seqConfigKernel S` under the law
`seqConfigMeasure (sfiniteSeq μ)` satisfies the Mecke equation with intensity `μ`. -/
theorem satisfiesMecke_sfiniteSeq (μ : Measure S) [SFinite μ] :
    SatisfiesMecke (seqConfigKernel S) (seqConfigMeasure (sfiniteSeq μ)) μ := by
  have h := satisfiesMecke_seqConfig (sfiniteSeq μ)
  rwa [sum_sfiniteSeq μ] at h

/-- **Existence.** Every s-finite measure `μ` is the intensity of a random measure, defined on
a probability space, that satisfies the Mecke equation. -/
theorem exists_satisfiesMecke {S : Type} [MeasurableSpace S] (μ : Measure S) [SFinite μ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω S),
      IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P μ :=
  ⟨SeqConfig S, inferInstance, seqConfigMeasure (sfiniteSeq μ), seqConfigKernel S,
    inferInstance, inferInstance, satisfiesMecke_sfiniteSeq μ⟩

end ProbabilityTheory

#print axioms ProbabilityTheory.satisfiesMecke_sfiniteSeq
#print axioms ProbabilityTheory.exists_satisfiesMecke
