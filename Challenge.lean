import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory
open scoped ENNReal

namespace HTFReview

/-- Laplace functional of the finite Poisson point measure. The law on measures
is the sum over the number of points, including the empty configuration. -/
theorem finitePoissonLaplace {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) (hf : Measurable f) (hf₀ : 0 ≤ f) :
    let law : Measure (Measure E) := Measure.sum fun k : ℕ =>
      (ENNReal.ofReal (Real.exp (-(μ Set.univ).toReal)) / (k.factorial : ℝ≥0∞)) •
        (Measure.pi fun _ : Fin k => μ).map (fun x => ∑ i, Measure.dirac (x i))
    (∫ m, Real.exp (-(∫ x, f x ∂m)) ∂law) =
      Real.exp (-(∫ x, (1 - Real.exp (-f x)) ∂μ)) := by
  sorry

end HTFReview
