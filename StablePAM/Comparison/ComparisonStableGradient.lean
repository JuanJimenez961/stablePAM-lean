import StablePAM.Comparison.ComparisonStableTest
import StablePAM.Noise.StableDensityTranslation

/-! The spatial gradient bound on the full half-open time interval, including time zero. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal
namespace StablePAM.SectionFour

noncomputable def windowGradientConstant (d : ℕ) (α : ℝ) (μ : Measure ℝ) :=
  (∫ y, |deriv (stableDensity μ) y|) / (stableNormalization α * (2:ℝ)^(d-1))^(1/α)

theorem windowGradientConstant_nonneg (d : ℕ) {α : ℝ} (μ : Measure ℝ) (ha : 1 < α) (ha2 : α < 2) :
    0 ≤ windowGradientConstant d α μ := by
  have hc := stableNormalization_pos ha ha2
  exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (Real.rpow_nonneg (by positivity) _)

theorem windowStableTest_gradient {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hR : windowClockRadius d α t ≤ R)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hs : s ∈ Ico 0 t) :
    LipschitzWith (windowGradientConstant d α μ * (t-s)^(-1/α)).toNNReal
      (deriv (windowStableTest d α R t μ f s)) := by
  have hc := stableNormalization_pos ha ha2
  let A := (stableNormalization α*(2:ℝ)^(d-1))^(1/α)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hσ := windowClockScale_pos hd ha.le hc hR hs.1 hs.2
  have hτ : 0 < (t-s)^(1/α) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
  have hl : A*(t-s)^(1/α) ≤ windowClockScale d α (stableNormalization α) R t s :=
    (windowClockScale_bounds hd ha.le hc hR hs.1 hs.2.le).1
  apply (stableSmooth_gradient_lipschitz hμ ha hf hσ).weaken
  apply Real.toNNReal_mono
  calc
    _ ≤ (∫ y, |deriv (stableDensity μ) y|)/(A*(t-s)^(1/α)) :=
      div_le_div_of_nonneg_left (integral_nonneg (fun _ => abs_nonneg _)) (mul_pos hA hτ) hl
    _ = _ := by
      rw [neg_div,Real.rpow_neg (sub_nonneg.mpr hs.2.le)]
      unfold windowGradientConstant
      dsimp [A]
      ring

end StablePAM.SectionFour
