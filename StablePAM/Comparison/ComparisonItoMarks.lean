import StablePAM.Comparison.ComparisonItoTerminal
import StablePAM.Comparison.ComparisonCutoffDefs

/-! Identification of the finite-band jump term with the manuscript's marked integral. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

theorem windowJump_on_slab (hβ : 0 < β) (ha : 0 ≤ a) (hR : 0 < R)
    (n : Measure (WindowAtom d)) (p : WindowAtom d) (hp : p.1 ∈ Ioo 0 t) :
    windowJump α β a b R t n p = (Ioc a b).indicator (fun z =>
      comparisonKappa d α R t (p.1,p.2.1) * (cutoffSol α β a b n (p.1,p.2.1)).toReal * z) p.2.2 := by
  have hs : p.1 ∈ Ioc 0 t := ⟨hp.1,hp.2.le⟩
  by_cases hz : p.2.2 ∈ Ioc a b
  · simp only [windowJump,stoppedWeight,ite_eq_left hs,weight,indicator_of_mem hz,comparisonKappa,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hβ.le (ha.trans hz.1.le)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
    field_simp
  · simp only [windowJump,stoppedWeight,ite_eq_left hs,weight,indicator_of_notMem hz,zero_mul,
      ENNReal.toReal_zero,mul_zero]

private theorem intensity_time_slab :
    (intensity d α).restrict (Prod.fst ⁻¹' Ioo 0 t) =
      (volume.restrict (Ioo 0 t)).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  unfold intensity
  congr 1
  ext p
  simp

/-- Rebracketing the time-space-mark Bochner integral for the original finite-band correction. -/
theorem terminal_increment_eq_band (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 < t) (W : WindowItoFamily t) :
    let X := fun s ω => compensatedM α β a b R t s (N ω)
    let j := fun ω => windowJump α β a b R t (N ω)
    (∫ ω, ∫ p in Prod.fst ⁻¹' Ioo 0 t, W.increment p.1 (X p.1 ω) (j ω p) ∂intensity d α ∂P) =
      comparisonMarkError N P α β a b R t (Ioc a b) W.v := by
  let X := fun s ω => compensatedM α β a b R t s (N ω)
  let j := fun ω => windowJump α β a b R t (N ω)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let spaceVol := (volume : Measure (Fin d → ℝ))
  let ν := levyMeasure α
  let H := fun ω (p : WindowAtom d) => W.increment p.1 (X p.1 ω) (j ω p)
  have hi := (compensatedM_ito_terminal (R := R) hN hα hβ.le ha hab ht W).2.1
  rw [intensity_time_slab] at hi
  have hs : ∀ᵐ s ∂μ, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with ω hω
  change (∫ p in Prod.fst ⁻¹' Ioo 0 t, H ω p ∂intensity d α) = _
  rw [intensity_time_slab]
  have hp := measurePreserving_prodAssoc μ spaceVol ν
  change Integrable (H ω) (μ.prod (spaceVol.prod ν)) at hω
  rw [← hp.integral_comp' (H ω)]
  have hr : Integrable (fun x => H ω (MeasurableEquiv.prodAssoc x)) ((μ.prod spaceVol).prod ν) := hp.integrable_comp_of_integrable hω
  rw [integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := spaceVol)).tendsto_ae hs] with q hq
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change W.increment q.1 (X q.1 ω) (j ω (q.1,q.2,z)) = _
  rw [show j ω (q.1,q.2,z) = _ from windowJump_on_slab hβ ha.le hR (N ω) (q.1,q.2,z) hq]
  by_cases hz : z ∈ Ioc a b
  · simp only [indicator_of_mem hz,W.increment_eq_remainder hq]
    rfl
  · simp only [indicator_of_notMem hz,WindowItoFamily.increment,mul_zero,add_zero,sub_self]

theorem compensatedM_ito_terminal_marks (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 < t) (W : WindowItoFamily t) :
    (∫ ω, W.f (compensatedM α β a b R t t (N ω)) ∂P) - W.v 0 0 =
      (∫ ω, ∫ s in Ioo 0 t, W.vs s (compensatedM α β a b R t s (N ω)) ∂volume ∂P) +
      comparisonMarkError N P α β a b R t (Ioc a b) W.v := by
  exact (compensatedM_ito_terminal (R := R) hN hα hβ.le ha hab ht W).2.2.trans
    (congrArg (_ + ·) (terminal_increment_eq_band hN hα hβ ha hab hR ht W))

end StablePAM.SectionFour
