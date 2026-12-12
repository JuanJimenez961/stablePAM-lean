import StablePAM.Comparison.ComparisonItoFormula

/-! Taking expectations in (4.15) and passing from the left limit to the current value. -/
open MeasureTheory ProbabilityTheory Set Filter Function
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t T : ℝ}

/-- The expected finite-time comparison identity, evaluated at the actual current state.
The correction is the mark-truncated Taylor remainder and is integrated against the
original (deterministic) intensity. -/
theorem compensatedM_ito_mean (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) (hTt : T ≤ t)
    (V : WindowItoTest T) :
    let X := fun s ω => compensatedM α β a b R t s (N ω)
    let j := fun ω => windowJump α β a b R t (N ω)
    Integrable (fun ω => V.v T (X T ω)) P ∧
    (∫ ω, V.v T (X T ω) ∂P) - V.v 0 0 =
      (∫ ω, ∫ s in Ioc 0 T, V.vs s (X s ω) ∂volume ∂P) +
      (∫ ω, ∫ p, V.correction p.1 (X p.1 ω) (j ω p) ∂intensity d α ∂P) := by
  let X := fun s ω => compensatedM α β a b R t s (N ω)
  let Xm := fun s ω => preWindowM α β a b R t s (N ω)
  let j := fun ω => windowJump α β a b R t (N ω)
  let D := fun ω => ∫ s in Ioc 0 T, V.vs s (Xm s ω)
  let L := windowTransform (d := d) V.linear α β a b R t
  let C := windowTransform (d := d) V.correction α β a b R t
  let J := fun ω => compInt L (intensity d α) (N ω)
  let Cn := fun ω => ∫ p, C p (N ω) ∂N ω
  let Cμ := fun ω => ∫ p, C p (N ω) ∂intensity d α
  have hL := windowTransform_compensation (R := R) (t := t) hN hα hβ ha hab
    V.measurable_linear V.bound_nonneg V.bound_linear
  have hC := windowTransform_compensation (R := R) (t := t) hN hα hβ ha hab
    V.measurable_correction (add_nonneg V.bound_nonneg V.bound_nonneg) V.bound_correction
  have iD : Integrable D P := by
    let F := fun v : Ω × ℝ => V.vs v.2 (Xm v.2 v.1)
    have hF : Measurable F := V.meas_vs.comp (measurable_snd.prodMk measurable_preWindowM)
    have hDom (ω : Ω) : ‖D ω‖ ≤ V.bound * volume.real (Ioc 0 T) :=
      norm_setIntegral_le_of_norm_le_const (by simp) (fun s hs => V.bound_vs s hs (Xm s ω))
    exact (integrable_const _).mono' (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).aestronglyMeasurable
      (ae_of_all _ hDom)
  have iJ : Integrable J P := hL.1.sub hL.2.1
  have iC : Integrable Cn P := hC.1
  have he : (fun ω => V.v T (X T ω) - V.v 0 0) =ᵐ[P] (fun ω => D ω + J ω + Cn ω) :=
    compensatedM_ito hN hα hβ ha hab hT hTt V
  have hends : Integrable (fun ω => V.v T (X T ω) - V.v 0 0) P := ((iD.add iJ).add iC).congr he.symm
  have hend : Integrable (fun ω => V.v T (X T ω)) P := by
    simpa only [Pi.add_def,sub_add_cancel] using hends.add (integrable_const (V.v 0 0))
  refine ⟨hend,?_⟩
  have eqD : D =ᵐ[P] (fun ω => ∫ s in Ioc 0 T, V.vs s (X s ω)) := by
    filter_upwards [ae_compensatedM_jumps (R := R) hN hα hβ ha hab (hT.le.trans hTt)] with ω H
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T)),
      ae_restrict_of_ae H.2.2] with s hs he
    change compensatedM α β a b R t (min s t) (N ω) = Xm s ω at he
    rw [min_eq_left (hs.2.trans hTt)] at he
    exact congrArg (V.vs s) he.symm
  have eqC : Cμ =ᵐ[P] (fun ω => ∫ p, V.correction p.1 (X p.1 ω) (j ω p) ∂intensity d α) := by
    filter_upwards [ae_compensatedM_jumps (R := R) hN hα hβ ha hab (hT.le.trans hTt)] with ω H
    apply integral_congr_ae
    have hh : (fun p : WindowAtom d => X (min p.1 t) ω) =ᵐ[intensity d α] (fun p => Xm p.1 ω) :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (g₁ := fun s => X (min s t) ω) (g₂ := fun s => Xm s ω) H.2.2
    filter_upwards [hh] with p he
    change V.correction p.1 (Xm p.1 ω) (j ω p) = V.correction p.1 (X p.1 ω) (j ω p)
    by_cases hs : p.1 ∈ Ioc 0 T
    · rw [min_eq_left (hs.2.trans hTt)] at he
      rw [he]
    · simp only [WindowItoTest.correction,ite_eq_right hs]
  have iDJ : Integrable (fun ω => D ω + J ω) P := iD.add iJ
  have hh := integral_congr_ae he
  rw [integral_sub hend (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add iDJ iC,integral_add iD iJ] at hh
  change (∫ ω, V.v T (X T ω) ∂P) - V.v 0 0 =
    (∫ ω, ∫ s in Ioc 0 T, V.vs s (X s ω) ∂volume ∂P) +
    (∫ ω, ∫ p, V.correction p.1 (X p.1 ω) (j ω p) ∂intensity d α ∂P)
  have hzero : (∫ ω, J ω ∂P) = 0 := hL.2.2.2
  have hcorr : (∫ ω, Cn ω ∂P) = ∫ ω, Cμ ω ∂P := hC.2.2.1
  rw [hzero,add_zero,hcorr,integral_congr_ae eqD,integral_congr_ae eqC] at hh
  exact hh

end StablePAM.SectionFour
