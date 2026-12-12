import StablePAM.Noise.StableDensityFourier
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness of the real density obtained by Fourier inversion. -/
open MeasureTheory ProbabilityTheory
open scoped ContDiff
namespace StablePAM

/-- Each Fourier derivative of the stable density is smooth in the spatial variable. -/
theorem stableDensityJet_contDiff {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 0 < α) (k : ℕ) :
    ContDiff ℝ ∞ (stableDensityJet μ k) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (stableDensityJet_derivative hμ ha k x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (stableDensityJet_derivative hμ ha k x).differentiableAt, by simp, ?_⟩
    rw [show deriv (stableDensityJet μ k) = stableDensityJet μ (k+1) from
      funext (fun x => (stableDensityJet_derivative hμ ha k x).deriv)]
    exact ih (k+1)

/-- The actual stable probability measure has a smooth Fourier density. -/
theorem stableDensity_contDiff {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 0 < α) : ContDiff ℝ ∞ (stableDensity μ) :=
  contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((stableDensityJet_contDiff hμ ha 0).comp contDiff_neg))

end StablePAM
