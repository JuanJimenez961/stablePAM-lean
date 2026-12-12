import StablePAM.Noise.StableLawSupport
import StablePAM.Noise.StableNormalization
import StablePAM.Comparison.WindowClock

/-! The positive generator bound (4.23) with the manuscript law, clock and normalization. -/
open MeasureTheory Set
namespace StablePAM.SectionFour

/-- Equation (4.22) at every positive smoothing scale for the standard stable law. -/
theorem stable_generator_identity {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hlaw : IsStandardStableLaw α μ) (hα : 1 < α) (hα2 : α < 2) (hσ : 0 < σ) (x : ℝ) :
    oneSidedGenerator α (smoothedAbs μ σ) x =
      2/(α-1) * ∫ y, absoluteGeneratorWeight α (x+σ*y) ∂μ := by
  obtain ⟨C,hC⟩ := exists_bounded_density_of_standardStableLaw hlaw (zero_lt_one.trans hα)
  let : NullSingletonClass μ := ⟨fun y => le_antisymm ((hC {y}).trans (by simp)) bot_le⟩
  exact oneSidedGenerator_smoothedAbs (integrable_id_of_standardStableLaw hlaw hα) hα hσ x
    (integrable_absoluteGeneratorWeight hC hα hα2 hσ x)

/-- Equation (4.23) for the law specified by its normalized stable characteristic function. -/
theorem stable_generator_uniform_positive {d : ℕ} (hd : 1 ≤ d) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α K t : ℝ} (hlaw : IsStandardStableLaw α μ)
    (hα : 1 < α) (hα2 : α < 2) (hK : 0 < K) (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧ ∀ R ≥ windowClockRadius d α t, ∀ s ∈ Icc (t/2) (3*t/4), ∀ x,
      |x| ≤ K → k ≤ oneSidedGenerator α
        (smoothedAbs μ (windowClockScale d α (stableNormalization α) R t s)) x := by
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_standardStableLaw hlaw hα
  obtain ⟨C,hC⟩ := exists_bounded_density_of_standardStableLaw hlaw (zero_lt_one.trans hα)
  exact windowClock_generator_uniform_positive hd μ hC (integrable_id_of_standardStableLaw hlaw hα)
    hα hα2 hK ht (stableNormalization_pos hα hα2)

end StablePAM.SectionFour
