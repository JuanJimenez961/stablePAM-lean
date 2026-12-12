import StablePAM.Comparison.ComparisonGeneratorLipschitz
import StablePAM.Noise.StableBackwardEquation

/-! All deterministic stable-window comparison estimates, with one constant uniform in
the radius and in the Lipschitz observable. -/
open MeasureTheory Set
namespace StablePAM.SectionFour

theorem windowComparisonBounds_uniform {d : ℕ} (hd : 1 ≤ d) {α : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R t : ℝ}, windowClockRadius d α t ≤ R → ∀ {f : ℝ → ℝ}, LipschitzWith 1 f →
      WindowComparisonBounds d α R t μ f K := by
  let D := windowGradientConstant d α μ
  let H := windowGeneratorConstant d α μ
  let L := windowGeneratorLipConstant d α μ
  let K := max (max D H) L
  have hD : D ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hH : H ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hL : L ≤ K := le_max_right ..
  refine ⟨K,(windowGradientConstant_nonneg d μ ha ha2).trans hD,?_⟩
  intro R t hR f hf
  refine ⟨?_,?_,?_,fun s hs x => stableSmooth_backward_generator hd hμ ha ha2 hR hs hf x⟩
  · intro s hs
    exact (windowStableTest_gradient hd hμ ha ha2 hR hf hs).weaken (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)))
  · intro s hs x
    exact (windowStableGenerator_bound hd hμ ha ha2 hR hf hs x).trans
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
  · intro s hs
    exact (windowStableGenerator_lipschitz hd hμ ha ha2 hR hf hs).weaken (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)))

end StablePAM.SectionFour
