import StablePAM
import Mathlib.Analysis.Calculus.Deriv.Abs

open MeasureTheory Set StablePAM StablePAM.SectionFour

namespace StableSmoothingReview

/-- Test Lemma 4.1 on the kink of the absolute value at the initial time and minimum radius. -/
theorem absolute_value_at_time_zero :
    let μ : Measure ℝ := standardStableLaw (3/2) (by norm_num) (by norm_num)
    let R := windowClockRadius 1 (3/2) 1
    let Ψ := windowStableTest 1 (3/2) R 1 μ abs
    let H := fun s : ℝ => ⨆ x : ℝ, |deriv (fun u => Ψ u x) s|
    (HasDerivAt (Ψ 0) (deriv (Ψ 0) 0) 0 ∧
      HasDerivAt (deriv (Ψ 0)) (deriv (deriv (Ψ 0)) 0) 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, |deriv (deriv (Ψ 0)) x| ≤ C) ∧
    (IntegrableOn H (Ioo 0 1) ∧ (∫ s in Ioo 0 1, H s) ≤
      (∫ y, |y| ∂μ) * windowClockScale 1 (3/2) (stableNormalization (3/2)) R 1 0) := by
  obtain ⟨C, hC, h⟩ := windowStableTest_smoothing (d := 1) (α := 3/2)
    (by decide) (by norm_num) (by norm_num)
  have clauses := h (t := 1) (R := windowClockRadius 1 (3/2) 1) zero_lt_one le_rfl
    (f := abs) lipschitzWith_one_norm
  obtain ⟨hsmooth, hbounds⟩ := clauses.2.1 0 ⟨le_rfl, zero_lt_one⟩
  have hfirst := (contDiff_infty.mp hsmooth 1).differentiable_one 0
  have hsecond := (contDiff_infty.mp hsmooth 2).differentiable_deriv_two 0
  refine ⟨⟨hfirst.hasDerivAt, hsecond.hasDerivAt⟩, ⟨C, hC, ?_⟩, clauses.2.2.2.1⟩
  intro x
  simpa only [sub_zero, Real.one_rpow, mul_one] using (hbounds x).2

#print axioms absolute_value_at_time_zero

/-- At terminal time the clock has run out, and the unsmoothed kink remains. -/
theorem absolute_value_at_terminal_time :
    let μ : Measure ℝ := standardStableLaw (3/2) (by norm_num) (by norm_num)
    let R := windowClockRadius 1 (3/2) 1
    let Ψ := windowStableTest 1 (3/2) R 1 μ abs
    windowClockScale 1 (3/2) (stableNormalization (3/2)) R 1 1 = 0 ∧
      Ψ 1 = abs ∧ ¬ DifferentiableAt ℝ (Ψ 1) 0 := by
  let μ : Measure ℝ := standardStableLaw (3/2) (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure μ := (standardStableLaw (3/2) (by norm_num) (by norm_num)).prop
  let R := windowClockRadius 1 (3/2) 1
  have hscale : windowClockScale 1 (3/2) (stableNormalization (3/2)) R 1 1 = 0 := by
    norm_num [windowClockScale]
  have htest : windowStableTest 1 (3/2) R 1 μ abs 1 = abs := by
    funext x
    simp [windowStableTest, hscale, stableSmooth]
  exact ⟨hscale, htest, htest.symm ▸ not_differentiableAt_abs_zero⟩

#print axioms absolute_value_at_terminal_time

end StableSmoothingReview
