import StablePAM.Comparison.ComparisonItoMean
import StablePAM.Comparison.ComparisonIntegral

/-! Integrable domination of the stopped window and deterministic-time left continuity. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
open scoped Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

/-- The first moment of the total absolute jump and compensation masses is finite, jointly
controlling all times even when the Poisson configuration has infinitely many points. -/
theorem windowJump_envelopes (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    let j := fun ω => windowJump α β a b R t (N ω)
    let B := fun ω => (∫ z, ‖j ω z‖ ∂N ω) + ∫ z, ‖j ω z‖ ∂intensity d α
    Integrable (fun v : Ω × WindowAtom d => j v.1 v.2) (P.prod (intensity d α)) ∧
    Integrable B P ∧ (∀ᵐ ω ∂P, ∀ s, ‖compensatedM α β a b R t (min s t) (N ω)‖ ≤ B ω) := by
  let j := fun ω => windowJump α β a b R t (N ω)
  have hh := windowTransform_compensation (R := R) (t := t) hN hα hβ ha hab
    (F := fun _ _ z => ‖z‖) (measurable_snd.comp measurable_snd).norm zero_le_one (by simp)
  have iN : Integrable (fun ω => ∫ z, ‖j ω z‖ ∂N ω) P := hh.1
  have iμ : Integrable (fun ω => ∫ z, ‖j ω z‖ ∂intensity d α) P := hh.2.1
  have hm : Measurable (uncurry j) := measurable_windowJump
  refine ⟨(integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,iμ⟩,iN.add iμ,?_⟩
  · filter_upwards [ae_compensatedM_primitives (R := R) hN hα hβ ha hab ht] with ω H
    exact H.2.1
  · filter_upwards [ae_compensatedM_primitives (R := R) hN hα hβ ha hab ht] with ω H
    intro s
    rw [H.2.2.1 s]
    apply (norm_sub_le ..).trans
    apply add_le_add
    · exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral H.1.norm (ae_of_all _ fun _ => norm_nonneg _))
    · exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral H.2.1.norm (ae_of_all _ fun _ => norm_nonneg _))

/-- Almost surely the path is left-continuous at the deterministic terminal time. -/
theorem ae_compensatedM_terminal_left (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun s => compensatedM α β a b R t s (N ω)) (𝓝[<] t)
      (𝓝 (compensatedM α β a b R t t (N ω))) := by
  filter_upwards [ae_compensatedM_primitives (R := R) hN hα hβ ha hab ht,ae_noise_time_slice_zero hN t] with ω H hz
  let j := windowJump α β a b R t (N ω)
  have he (ν : Measure (WindowAtom d)) (hν : Integrable j ν) (hn : ν {z | z.1 = t} = 0) :
      timePrimitive Prod.fst ν j t = timePrelimit Prod.fst ν j t := by
    have hh := timePrimitive_sub_prelimit measurable_fst hν t
    have h0 : ν.restrict (Prod.fst ⁻¹' {t}) = 0 := Measure.restrict_eq_zero.mpr hn
    rw [h0,integral_zero_measure] at hh
    exact sub_eq_zero.mp hh
  have hr := H.2.2.1 t
  rw [min_self,he _ H.1 hz,he _ H.2.1 (time_slice_null _ _)] at hr
  rw [hr]
  apply ((timePrimitive_left measurable_fst H.1 t).sub (timePrimitive_left measurable_fst H.2.1 t)).congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
  simpa only [min_eq_left (show s ≤ t from (show s < t from hs).le)] using (H.2.2.1 s).symm

end StablePAM.SectionFour
