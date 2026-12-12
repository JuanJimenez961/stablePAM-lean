/-
Superposition of independent random measures.

On the product space `ℕ → X` with the product law `Measure.infinitePi μ`, let the `n`-th
coordinate carry a random measure `K n` that satisfies the Mecke equation with intensity `ν n`
under `μ n`.  Then the sum `ω ↦ Σ_n K n (ω n)` satisfies the Mecke equation with intensity
`Σ_n ν n` (`satisfiesMecke_superKernel`).
-/
import PoissonRM.Mecke
import PoissonRM.InfinitePi

open MeasureTheory ENNReal Function

namespace ProbabilityTheory

variable {S : Type*} [MeasurableSpace S] {X : Type*} [MeasurableSpace X]

/-- The sum of the random measures `K n (ω n)`, as a kernel on the product space. -/
noncomputable def superKernel (K : ℕ → Kernel X S) : Kernel (ℕ → X) S :=
  Kernel.sum fun n => (K n).comap (fun ω : ℕ → X => ω n) (measurable_pi_apply n)

instance (K : ℕ → Kernel X S) [∀ n, IsSFiniteKernel (K n)] :
    IsSFiniteKernel (superKernel K) := by
  unfold superKernel
  infer_instance

lemma superKernel_apply (K : ℕ → Kernel X S) (ω : ℕ → X) :
    superKernel K ω = Measure.sum fun n => K n (ω n) := rfl

/-- The sum of all the random measures except the `n`-th one. -/
noncomputable def superRest (K : ℕ → Kernel X S) (n : ℕ) (ω : ℕ → X) : Measure S :=
  Measure.sum fun j => if j = n then 0 else K j (ω j)

lemma superKernel_update (K : ℕ → Kernel X S) (n : ℕ) (ω : ℕ → X) (a : X) :
    superKernel K (update ω n a) = K n a + superRest K n ω := by
  ext s hs
  rw [superKernel_apply, add_apply, superRest, Measure.sum_apply _ hs,
    Measure.sum_apply _ hs, tsum_eq_add_tsum_ite n, update_self]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hj : j = n
  · simp [hj]
  · simp [hj]

/-- **Superposition.** The sum of independent random measures that satisfy the Mecke equation
with intensities `ν n` satisfies the Mecke equation with intensity `Σ_n ν n`. -/
theorem satisfiesMecke_superKernel (K : ℕ → Kernel X S) [∀ n, IsSFiniteKernel (K n)]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] (ν : ℕ → Measure S)
    [∀ n, SFinite (ν n)] (hK : ∀ n, SatisfiesMecke (K n) (μ n) (ν n)) :
    SatisfiesMecke (superKernel K) (Measure.infinitePi μ) (Measure.sum ν) := by
  refine ⟨fun F hF1 hF2 => ?_⟩
  have hH : ∀ n, Measurable fun ω : ℕ → X =>
      ∫⁻ p, F p (superKernel K ω) ∂(K n (ω n)) := fun n =>
    Measurable.lintegral_kernel_prod_right'
      (κ := (K n).comap (fun ω : ℕ → X => ω n) (measurable_pi_apply n))
      (f := fun v : (ℕ → X) × S => F v.2 (superKernel K v.1)) (hF1.comp measurable_swap)
  have claim : ∀ n, ∫⁻ ω, ∫⁻ p, F p (superKernel K ω) ∂(K n (ω n)) ∂(Measure.infinitePi μ)
      = ∫⁻ p, ∫⁻ ω, F p (superKernel K ω + Measure.dirac p) ∂(Measure.infinitePi μ)
        ∂(ν n) := by
    intro n
    rw [lintegral_infinitePi_update μ n (hH n)]
    have inner : ∀ ω : ℕ → X,
        ∫⁻ a, ∫⁻ p, F p (superKernel K (update ω n a)) ∂(K n (update ω n a n)) ∂(μ n)
          = ∫⁻ p, ∫⁻ a, F p (superKernel K (update ω n a) + Measure.dirac p) ∂(μ n)
            ∂(ν n) := by
      intro ω
      have hupd : Measurable fun u : S × X => (u.1, update ω n u.2) :=
        measurable_fst.prodMk ((measurable_update ω).comp measurable_snd)
      have h1 : Measurable fun u : S × X => F u.1 (K n u.2 + superRest K n ω) := by
        have h := hF1.comp hupd
        simp only [Function.comp_def, superKernel_update] at h
        exact h
      have h2 : Measurable fun u : S × X =>
          F u.1 (K n u.2 + Measure.dirac u.1 + superRest K n ω) := by
        have h := hF2.comp hupd
        simp only [Function.comp_def, superKernel_update] at h
        have e : (fun u : S × X => F u.1 (K n u.2 + Measure.dirac u.1 + superRest K n ω))
            = fun u => F u.1 (K n u.2 + superRest K n ω + Measure.dirac u.1) :=
          funext fun u => by rw [add_right_comm]
        rw [e]
        exact h
      have hm := (hK n).mecke (fun p m => F p (m + superRest K n ω)) h1 h2
      simp_rw [update_self, superKernel_update]
      rw [hm]
      refine lintegral_congr fun p => lintegral_congr fun a => ?_
      rw [add_right_comm]
    simp_rw [inner]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      have hp : Measurable fun ω : ℕ → X => F p (superKernel K ω + Measure.dirac p) := by
        have h := hF2.comp (measurable_const.prodMk measurable_id :
          Measurable fun ω : ℕ → X => (p, ω))
        exact h
      rw [lintegral_infinitePi_update μ n hp]
    · refine Measurable.aemeasurable ?_
      have h := hF2.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) :
        Measurable fun v : ((ℕ → X) × S) × X => (v.1.2, update v.1.1 n v.2))
      exact Measurable.lintegral_prod_right'
        (f := fun v : ((ℕ → X) × S) × X =>
          F v.1.2 (superKernel K (update v.1.1 n v.2) + Measure.dirac v.1.2)) h
  have hsum : ∀ ω : ℕ → X, ∫⁻ p, F p (superKernel K ω) ∂(superKernel K ω)
      = ∑' n, ∫⁻ p, F p (superKernel K ω) ∂(K n (ω n)) := fun ω =>
    lintegral_sum_measure (fun p => F p (superKernel K ω)) fun n => K n (ω n)
  simp_rw [hsum]
  rw [lintegral_tsum fun n => (hH n).aemeasurable, lintegral_sum_measure]
  exact tsum_congr claim

end ProbabilityTheory

#print axioms ProbabilityTheory.satisfiesMecke_superKernel
