/-
Audit script: the hypotheses of the main theorems can be satisfied.
Each `example` applies a main theorem with concrete parameters; all side conditions are
closed by `norm_num` or by lemmas of the libraries.

Run: `lake env lean scripts/Instances.lean`
-/
import PoissonRM
import StablePAM

open MeasureTheory ProbabilityTheory StablePAM

/-! The Lévy measure is not the zero measure, so the noise is not trivial. -/
example : levyMeasure (3 / 2) ≠ 0 := by
  intro h
  have h1 := lintegral_weightTop (α := 3 / 2) (β := 1) (a := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 : massTop (3 / 2) 1 1 = 3 := by
    unfold massTop
    norm_num
  rw [h, lintegral_zero_measure, h2] at h1
  norm_num at h1

/-! Section 2.1: existence of the cut-off solution `u_{(a,b]}`, `d = 3`, `α = 3/2`, `β = 1`,
`(a, b] = (1/2, 2]`. -/
example := exists_cutoffSol 3 (α := 3 / 2) (β := 1) (a := 1 / 2) (b := 2) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)

/-! Theorem 2.4 for a general noise (`exists_solution`): `d = 1, 2, 3`, `α = 3/2`, `β = 1`. -/
example := exists_solution 1 (α := 3 / 2) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)
example := exists_solution 2 (α := 3 / 2) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)
example := exists_solution 3 (α := 3 / 2) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

/-! Theorem 2.4 with the moment bound (`exists_solution_moment`): `d = 1, 2, 3`, `α = 3/2`,
`β = 1`. -/
example := exists_solution_moment 1 (α := 3 / 2) (β := 1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
example := exists_solution_moment 2 (α := 3 / 2) (β := 1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
example := exists_solution_moment 3 (α := 3 / 2) (β := 1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

/-! Theorem 2.4 along the levels `1/(k+1)` on the sample space of `Limit.lean`,
`d = 2`, `α = 3/2`, `β = 1`, `(t, x) = (1, 0)`. -/
example := tendsto_levelSol (d := 2) (α := 3 / 2) (β := 1) (a := invLevel) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) invLevel_pos invLevel_anti (1, 0) (by norm_num)

/-! The moment bound (2.19): `d = 2`, `α = 3/2`, `β = 1`, exponent `5/4`, levels `1/(k+1)`,
`(t, x) = (1, 0)`. -/
example (k : ℕ) := lintegral_levelSol_rpow_le' (d := 2) (α := 3 / 2) (β := 1) (a := invLevel)
  (e := 5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) invLevel_pos
  invLevel_anti (by norm_num) (by norm_num) k (1, 0) (by norm_num)

/-! The moment of the limit: same parameters. -/
example := lintegral_limitSol_rpow_le (d := 2) (α := 3 / 2) (β := 1) (a := invLevel)
  (e := 5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) invLevel_pos
  invLevel_anti (by norm_num) (by norm_num) (1, 0) (by norm_num)

/-! (2.19) in the form of the manuscript, for the noise of `exists_poisson`: `d = 2`, `α = 3/2`,
`q = 5/4`, `T = 1`, `β = 1/2`, `a = 1/3`, `(r, x) = (1/2, 0)`. -/
example {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {N : ProbabilityTheory.Kernel Ω (Atom (Fin 2 → ℝ))}
    [ProbabilityTheory.IsSFiniteKernel N]
    (hM : ProbabilityTheory.SatisfiesMecke N P (intensity 2 (3 / 2))) :=
  moments_uniform (e := 5 / 4) (T := 1) (β := 1 / 2) (a := 1 / 3) (r := 1 / 2) hM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0

/-! Stationarity of the solution, for any noise with the Mecke equation: `d = 2`, `α = 3/2`,
`β = 1`, `t = 1`, two points and a shift. -/
example {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {N : ProbabilityTheory.Kernel Ω (Atom (Fin 2 → ℝ))}
    [ProbabilityTheory.IsSFiniteKernel N]
    (hM : ProbabilityTheory.SatisfiesMecke N P (intensity 2 (3 / 2))) :=
  map_solLimit_shift (β := 1) (t := 1) hM (by norm_num) (by norm_num) (by norm_num)
    ![0, fun _ => 1] (fun _ => 5)

/-! Conditional moment of order `p = 7/4 > α` given the atoms with marks `> 1`, for the limit
`u`: `d = 1`, `α = 3/2`, `β = 1`, weight `f = 1`, `(t, x) = (1, 0)`. -/
example {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {N : ProbabilityTheory.Kernel Ω (Atom (Fin 1 → ℝ))}
    [ProbabilityTheory.IsSFiniteKernel N]
    (hM : ProbabilityTheory.SatisfiesMecke N P (intensity 1 (3 / 2))) :=
  lintegral_mul_solLimit_rpow_le_cond (β := 1) (p := 7 / 4) (f := fun _ => 1) hM (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) measurable_const (1, 0) (by norm_num)

/-! The mild equation (1.7) for any noise with the Mecke equation, under the finiteness of
`Ψ_p(N_>)`, `Ψ_{p'}(N_>)`: `d = 1`, `α = 3/2`, `β = 1`, `p = 7/4`, `p' = 15/8`, `(t, x) = (1, 0)`. -/
example {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {N : ProbabilityTheory.Kernel Ω (Atom (Fin 1 → ℝ))}
    [ProbabilityTheory.IsSFiniteKernel N]
    (hM : ProbabilityTheory.SatisfiesMecke N P (intensity 1 (3 / 2)))
    (hΦ : ∀ᵐ ω ∂P, Psi (3 / 2) 1 (7 / 4) (1, 0) ((N ω).restrict (markSet (Set.Ioi 1))) < ⊤
      ∧ Psi (3 / 2) 1 (15 / 8) (1, 0) ((N ω).restrict (markSet (Set.Ioi 1))) < ⊤) :=
  tendstoInMeasure_mild (β := 1) (p := 7 / 4) (p' := 15 / 8) (q := (1, 0)) hM (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hΦ
/-! Sections 3–4 (files of the other session): the hypotheses of the unconditional results can
be satisfied.  `d = 1`, `α = 3/2`, `p = 7/4`, `β = 1/2`, `a = 1/2`, `b = 1`, `R = 1`, `t = 1`. -/
section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 1 → ℝ))} [IsSFiniteKernel N]
  (hM : SatisfiesMecke N P (intensity 1 (3 / 2)))
include hM

example := WindowFubini.averaged_cutoffSol (α := 3 / 2) (β := 1 / 2) (a := 1 / 2) (b := 1)
  (t := 1) 1 hM (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example := SectionFour.critical_field_uniform (β := 1 / 2) (a := 1 / 2) (b := 1) (p := 7 / 4)
  hM (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by simp) ((1 : ℝ), (0 : Fin 1 → ℝ)) (by norm_num)
  (T := 1) (by norm_num)

example := SectionFour.compensatedM_uniform_L1 (β := 1 / 2) (a := 1 / 2) (b := 1) (R := 1)
  (s := 1 / 2) (t := 1) (p := 7 / 4) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by simp)

example := SectionFour.martingaleM_martingale (β := 1 / 2) (a := 1 / 2) (b := 1) (R := 1)
  (t := 1) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end
