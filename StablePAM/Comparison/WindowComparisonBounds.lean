import StablePAM.Comparison.ComparisonStableTest

/-! Deterministic estimates for the normalized stable smoothing used throughout Section 4. -/
open MeasureTheory Set
namespace StablePAM.SectionFour

structure WindowComparisonBounds (d : ℕ) (α R t : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (K : ℝ) : Prop where
  gradient : ∀ s ∈ Ico 0 t, LipschitzWith (K*(t-s)^(-1/α)).toNNReal
    (deriv (windowStableTest d α R t μ f s))
  generator : ∀ s ∈ Ioo 0 t, ∀ x, |windowStableGenerator d α R t μ f s x| ≤ K*(t-s)^(-(α-1)/α)
  generatorLip : ∀ s ∈ Ioo 0 t, LipschitzWith (K*(t-s)^(-1:ℝ)).toNNReal
    (windowStableGenerator d α R t μ f s)
  backward : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u => windowStableTest d α R t μ f u x)
    (-windowClockDensity d α R t s * windowStableGenerator d α R t μ f s x) s

end StablePAM.SectionFour
