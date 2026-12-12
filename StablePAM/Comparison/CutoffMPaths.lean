import StablePAM.Blocks.InsertedMass
import Mathlib.Analysis.BoundedVariation

/-! The stopped process as a difference of two cumulative finite time measures. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace StablePAM.SectionFour
open WindowFubini

private theorem cumulative_regular (μ : Measure ℝ) [IsFiniteMeasure μ] :
    let f := fun s => μ.real (Iic s)
    IsCadlag f ∧ BoundedVariationOn f univ := by
  let f := fun s => μ.real (Iic s)
  have hmono : Monotone f := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  refine ⟨⟨?_, fun x => ⟨_, hmono.tendsto_leftLim x⟩⟩,
    (hmono.monotoneOn univ).boundedVariationOn (C := μ.real univ) ?_⟩
  · apply isRightContinuous_iff_continuousWithinAt_Ici.mpr
    intro x
    have h := ((integrable_const (μ := μ) (1:ℝ)).integrableOn (s := Ioi x)).continuousWithinAt_Ici_primitive_Ioi
    have he (s : ℝ) : μ.real (Iic s) = μ.real univ - ∫ _ in Ioi s, (1:ℝ) ∂μ := by
      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]
      simp
    simp_rw [he]
    exact continuousWithinAt_const.sub h
  · intro x _
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)

private theorem variation_sub {f g : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) : BoundedVariationOn (f-g) univ := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)
  apply iSup_le
  rintro ⟨n,u,hu,hU⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i))) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Pi.sub_apply,sub_eq_add_neg,edist_neg_neg] using
        edist_add_add_le (f (u (i+1))) (-(g (u (i+1)))) (f (u i)) (-(g (u i)))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (eVariationOn.sum_le hu hU) (eVariationOn.sum_le hu hU)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t : ℝ}

/-- Almost surely the compensated integral itself, stopped at the horizon, is càdlàg
and has finite total variation. The same event works for every evaluation time. -/
theorem compensatedM_paths (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, let X := fun s => compensatedM α β a b R t (min s t) (N ω)
      IsCadlag X ∧ BoundedVariationOn X univ := by
  filter_upwards [cutoffM_eq_compensated (R := R) hN hα hβ ha hab ht le_rfl] with ω hω
  let f := stoppedWeight α β a b R t t (N ω)
  let timeMass := fun (ν : Measure (Atom (Fin d → ℝ))) => (ν.withDensity f).map Prod.fst
  have htime (ν : Measure (Atom (Fin d → ℝ))) (s : ℝ) :
      (∫⁻ z, stoppedWeight α β a b R t (min s t) (N ω) z ∂ν).toReal = (timeMass ν).real (Iic s) := by
    rw [measureReal_def, show timeMass ν = _ from rfl, Measure.map_apply measurable_fst measurableSet_Iic,
      withDensity_apply _ (measurableSet_Iic.preimage measurable_fst), ← lintegral_indicator
        (measurableSet_Iic.preimage measurable_fst)]
    congr 1
    apply lintegral_congr
    intro z
    by_cases hs : z.1 ≤ s <;> simp [f,stoppedWeight,indicator,mem_Ioc,le_min_iff,hs]
  have hfinite (ν : Measure (Atom (Fin d → ℝ))) (hv : ∫⁻ z, f z ∂ν < ∞) : IsFiniteMeasure (timeMass ν) := by
    constructor
    simpa [timeMass, Measure.map_apply measurable_fst, withDensity_apply] using hv
  let _ := hfinite (N ω) hω.1
  let _ := hfinite (intensity d α) hω.2.1
  have h₁ := cumulative_regular (timeMass (N ω))
  have h₂ := cumulative_regular (timeMass (intensity d α))
  let k := R ^ (-(d : ℝ)/α) / β
  let X := fun s => compensatedM α β a b R t (min s t) (N ω)
  have he : X = (fun _ : ℝ => k) * ((fun s => (timeMass (N ω)).real (Iic s)) -
      fun s => (timeMass (intensity d α)).real (Iic s)) := by
    funext s
    change k * (_ - _) = k * (_ - _)
    rw [htime, htime]
  change IsCadlag X ∧ BoundedVariationOn X univ
  rw [he]
  have hk : BoundedVariationOn (fun _ : ℝ => k) univ :=
    ((monotone_const (c := k)).monotoneOn (univ : Set ℝ)).boundedVariationOn (C := |k|) (fun _ _ => le_rfl)
  exact ⟨IsCadlag.const.mul (h₁.1.sub h₂.1), hk.mul (variation_sub h₁.2 h₂.2)⟩

/-- At the terminal time the spatial window is the original box. -/
theorem compensatedM_terminal (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, compensatedM α β a b R t t (N ω) =
      (∫ x, (cutoffSol α β a b (N ω) (t,x)).toReal - 1 ∂boxMeasure d R) / (β * R ^ ((d:ℝ)/α)) := by
  have hm := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((t,v.2),v.1))
  have hm' : Measurable fun v : Ω × (Fin d → ℝ) => cutoffSol α β a b (N v.1) (t,v.2) := hm
  have hf : (∫⁻ ω, ∫⁻ x, cutoffSol α β a b (N ω) (t,x) ∂boxMeasure d R ∂P) ≠ ∞ := by
    rw [lintegral_lintegral_swap hm'.aemeasurable]
    simp [lintegral_cutoffSol hN hα hβ.le ha hab ht]
  filter_upwards [cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab ht le_rfl,
    ae_lt_top (hm'.lintegral_prod_right' (ν := boxMeasure d R)) hf] with ω h hfin
  have hu := hm'.comp (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (ω,x))
  change Measurable (fun x => cutoffSol α β a b (N ω) (t,x)) at hu
  rw [← h.2.2, cutoffM, heatWindow, ite_eq_left rfl,
    integral_sub (integrable_toReal_of_lintegral_ne_top hu.aemeasurable hfin.ne) (integrable_const _),
    integral_toReal hu.aemeasurable (ae_lt_top hu hfin.ne), integral_const, smul_eq_mul, mul_one,
    neg_div, Real.rpow_neg hR.le, measureReal_def]
  ring

end StablePAM.SectionFour
