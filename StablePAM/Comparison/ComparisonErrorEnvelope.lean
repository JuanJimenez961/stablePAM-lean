import StablePAM.Windows.WindowKernelNorm
import StablePAM.Comparison.ComparisonRemainder

/-! Absolute integrability and Fubini for the signed cutoff errors. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal
namespace StablePAM.SectionFour
attribute [local irreducible] compensatedM cutoffSol comparisonKappa
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t : ℝ}
abbrev ErrorSpace (d : ℕ) := ℝ × (Fin d → ℝ)

noncomputable def markErrorIntegrand (N : Kernel Ω (Atom (Fin d → ℝ))) (α β a b R t : ℝ)
    (v : ℝ → ℝ → ℝ) (w : (Ω × ErrorSpace d) × ℝ) : ℝ :=
  jumpRemainder (v w.1.2.1) (compensatedM α β a b R t w.1.2.1 (N w.1.1))
    (comparisonKappa d α R t w.1.2 * (cutoffSol α β a b (N w.1.1) w.1.2).toReal*w.2)

theorem measurable_markErrorIntegrand {v : ℝ → ℝ → ℝ} (hv : Measurable (uncurry v))
    (hvx : Measurable (uncurry fun s => deriv (v s))) :
    Measurable (markErrorIntegrand N α β a b R t v) := by
  let X := fun w : (Ω × ErrorSpace d) × ℝ => compensatedM α β a b R t w.1.2.1 (N w.1.1)
  let C := fun w : (Ω × ErrorSpace d) × ℝ => comparisonKappa d α R t w.1.2 *
    (cutoffSol α β a b (N w.1.1) w.1.2).toReal*w.2
  have hx : Measurable X := (measurable_compensatedM_time (N := N) (α := α) (β := β) (a := a) (b := b) (R := R) (t := t)).comp (by fun_prop : Measurable fun w : (Ω × ErrorSpace d) × ℝ => (w.1.2.1,w.1.1))
  have hu := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun w : (Ω × ErrorSpace d) × ℝ => (w.1.2,w.1.1))
  have hc : Measurable C := (((measurable_comparisonKappa d α R t).comp (measurable_snd.comp measurable_fst)).mul hu.ennreal_toReal).mul measurable_snd
  have hs : Measurable (fun w : (Ω × ErrorSpace d) × ℝ => w.1.2.1) := by fun_prop
  exact ((hv.comp (hs.prodMk (hx.add hc))).sub (hv.comp (hs.prodMk hx))).sub (hc.mul (hvx.comp (hs.prodMk hx)))

/-- Swapping expectation and space-time in the absolute integral does not need a prior moment bound. -/
theorem markErrorEnvelope {v : ℝ → ℝ → ℝ} (hv : Measurable (uncurry v))
    (hvx : Measurable (uncurry fun s => deriv (v s))) (I : Set ℝ) {H : ℝ → ℝ≥0∞}
    (he : ∀ s ∈ Ioo 0 t, (∫⁻ y, ∫⁻ ω, ∫⁻ z in I,
        ‖markErrorIntegrand N α β a b R t v ((ω,(s,y)),z)‖ₑ ∂levyMeasure α ∂P) ≤ H s) :
    (∫⁻ w, ‖markErrorIntegrand N α β a b R t v w‖ₑ
      ∂((P.prod ((volume.restrict (Ioo 0 t)).prod volume)).prod ((levyMeasure α).restrict I))) ≤
      ∫⁻ s in Ioo 0 t, H s := by
  let Q : Measure (ErrorSpace d) := (volume.restrict (Ioo 0 t)).prod volume
  let F := markErrorIntegrand N α β a b R t v
  have hF : Measurable F := measurable_markErrorIntegrand hv hvx
  have hG : Measurable fun w : Ω × ErrorSpace d => ∫⁻ z in I, ‖F (w,z)‖ₑ ∂levyMeasure α :=
    hF.eNorm.lintegral_prod_right'
  rw [lintegral_prod _ hF.eNorm.aemeasurable,lintegral_prod _ hG.aemeasurable,lintegral_lintegral_swap hG.aemeasurable]
  rw [lintegral_prod _ hG.lintegral_prod_left'.aemeasurable]
  exact setLIntegral_mono' measurableSet_Ioo he

/-- A finite bound on the full absolute integral also proves integrability of the signed
inner integral and bounds the original probability-first expression. -/
theorem comparisonMarkError_of_envelope {v : ℝ → ℝ → ℝ} (hv : Measurable (uncurry v))
    (hvx : Measurable (uncurry fun s => deriv (v s))) (I : Set ℝ) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (he : (∫⁻ w, ‖markErrorIntegrand N α β a b R t v w‖ₑ
      ∂((P.prod ((volume.restrict (Ioo 0 t)).prod volume)).prod ((levyMeasure α).restrict I))) ≤ C) :
    Integrable (markErrorIntegrand N α β a b R t v)
      ((P.prod ((volume.restrict (Ioo 0 t)).prod volume)).prod ((levyMeasure α).restrict I)) ∧
    Integrable (fun w : Ω × ErrorSpace d => ∫ z in I, markErrorIntegrand N α β a b R t v (w,z) ∂levyMeasure α)
      (P.prod ((volume.restrict (Ioo 0 t)).prod volume)) ∧
    ‖comparisonMarkError N P α β a b R t I v‖ₑ ≤ C := by
  let F := markErrorIntegrand N α β a b R t v
  have hF : Measurable F := measurable_markErrorIntegrand hv hvx
  have hi : Integrable F ((P.prod ((volume.restrict (Ioo 0 t)).prod volume)).prod ((levyMeasure α).restrict I)) :=
    ⟨hF.aestronglyMeasurable,he.trans_lt hC.lt_top⟩
  refine ⟨hi,hi.integral_prod_left,?_⟩
  change ‖∫ ω, ∫ q, ∫ z in I, F ((ω,q),z) ∂levyMeasure α ∂((volume.restrict (Ioo 0 t)).prod volume) ∂P‖ₑ ≤ C
  rw [← integral_prod _ hi.integral_prod_left,← integral_prod _ hi]
  exact (eNorm_integral_le_lintegral_eNorm _).trans he

end StablePAM.SectionFour
