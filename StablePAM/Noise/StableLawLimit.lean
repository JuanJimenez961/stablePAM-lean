import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Constructing a probability law from a pointwise limit of characteristic functions. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace StablePAM

/-- The law of a sum of n independent variables of law μ. The empty sum has law δ₀. -/
noncomputable def convolutionPower (μ : ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure ℝ
  | 0 => ⟨Measure.dirac 0,inferInstance⟩
  | n+1 => ⟨((convolutionPower μ n : ProbabilityMeasure ℝ) : Measure ℝ) ∗ (μ : Measure ℝ),inferInstance⟩

theorem charFun_convolutionPower (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    charFun (convolutionPower μ n : Measure ℝ) t = charFun (μ : Measure ℝ) t ^ n := by
  induction n with
  | zero => simp [convolutionPower,charFun_dirac]
  | succ n ih => simpa [convolutionPower,charFun_conv,pow_succ] using congrArg (· * charFun (μ:Measure ℝ) t) ih

/-- Existence part of Lévy continuity, with no candidate measure as an input. -/
theorem exists_probabilityMeasure_of_charFun_limit (μ : ℕ → ProbabilityMeasure ℝ) {φ : ℝ → ℂ}
    (h0 : ContinuousAt φ 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (φ t))) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t, charFun (ν : Measure ℝ) t = φ t := by
  have tight := isTightMeasureSet_of_tendsto_charFun h0 h
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa [Set.range] using tight
  obtain ⟨ν,_,k,hk,hν⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,fun t => ?_⟩
  exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t)
    ((h t).comp hk.tendsto_atTop)

/-- Existence for limits of sums of independent triangular-array rows. -/
theorem exists_probabilityMeasure_of_charFun_pow_limit (μ : ℕ → ProbabilityMeasure ℝ) {φ : ℝ → ℂ}
    (h0 : ContinuousAt φ 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure ℝ) t ^ n) atTop (𝓝 (φ t))) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t, charFun (ν : Measure ℝ) t = φ t := by
  apply exists_probabilityMeasure_of_charFun_limit (fun n => convolutionPower (μ n) n) h0
  simpa only [charFun_convolutionPower] using h

end StablePAM
