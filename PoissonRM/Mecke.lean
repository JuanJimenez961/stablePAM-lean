/-
The Mecke equation for a random measure represented by a kernel.

    E ∫ F(p, N) N(dp) = ∫ E F(p, N + δ_p) μ(dp)

The classical characterization uses product-measurable nonnegative test functions
(Last–Penrose, *Lectures on the Poisson Process*, Theorem 4.1). The hypothesis
`SatisfiesMecke N P μ` used here admits every test for which both compositions in
the equation are measurable on `S × Ω`. The finite construction in
`PoissonRM/FiniteConfig.lean` and the s-finite construction in
`PoissonRM/SigmaFinite.lean` establish this identity for the project’s noise.
-/
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- **Mecke equation** for the random measure `N` under `P`, with intensity `μ`. -/
structure SatisfiesMecke (N : Kernel Ω S) (P : Measure Ω) (μ : Measure S) : Prop where
  mecke : ∀ F : S → Measure S → ℝ≥0∞,
    Measurable (fun u : S × Ω => F u.1 (N u.2)) →
    Measurable (fun u : S × Ω => F u.1 (N u.2 + Measure.dirac u.1)) →
    ∫⁻ ω, ∫⁻ p, F p (N ω) ∂(N ω) ∂P = ∫⁻ p, ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P ∂μ

end ProbabilityTheory
