import StablePAM.Comparison.ComparisonItoChain
import StablePAM.Comparison.ComparisonItoTerms

/-! The pathwise finite-cutoff Itô identity for the compensated window martingale. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t T : ℝ}

/-- Manuscript (4.15) on a compact time strip. The stochastic term is the difference of
the two real integrals and the correction is evaluated at the pointwise marked amplitude. -/
theorem compensatedM_ito (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) (hTt : T ≤ t)
    (V : WindowItoTest T) :
    ∀ᵐ ω ∂P, let n := N ω
      let L := windowTransform V.linear α β a b R t
      let C := windowTransform V.correction α β a b R t
      V.v T (compensatedM α β a b R t T n) - V.v 0 0 =
        (∫ s in Ioc 0 T, V.vs s (preWindowM α β a b R t s n)) +
          compInt L (intensity d α) n + ∫ z, C z n ∂n := by
  have ht := hT.le.trans hTt
  filter_upwards [ae_compensatedM_primitives (R := R) hN hα hβ ha hab ht,
    ae_compensatedM_jumps (R := R) hN hα hβ ha hab ht] with ω H J
  let n := N ω
  let j := windowJump α β a b R t n
  let X := fun s => compensatedM α β a b R t (min s t) n
  let Xm := fun s => preWindowM α β a b R t s n
  let S := (Prod.fst : WindowAtom d → ℝ) ⁻¹' Ioc 0 T
  let g := fun z : WindowAtom d => V.secant z.1 (Xm z.1) (X z.1) * j z
  let L := fun z : WindowAtom d => windowTransform V.linear α β a b R t z n
  let C := fun z : WindowAtom d => windowTransform V.correction α β a b R t z n
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioc
  obtain ⟨hj,hi,hX,hL⟩ := H
  have hjm : Measurable j := measurable_windowJump.comp (measurable_const.prodMk measurable_id :
    Measurable fun z : WindowAtom d => (ω,z))
  have h := timePrimitive_change_of_variables measurable_fst hjm hj hi hT V hX hL
  have hz : X 0 = 0 := by
    change compensatedM α β a b R t (min 0 t) n = 0
    rw [min_eq_left ht]
    simp only [compensatedM,stoppedWeight,Ioc_self,notMem_empty,ite_false,lintegral_zero,sub_self,mul_zero]
  have heT : X T = compensatedM α β a b R t T n := by simp [X,min_eq_left hTt]
  have il : Integrable L n := by
    refine (hj.norm.const_mul V.bound).mono' ?_ (ae_of_all _ fun z => V.bound_linear z.1 (Xm z.1) (j z))
    exact ((measurable_windowTransform V.measurable_linear).comp (measurable_const.prodMk measurable_id :
      Measurable fun z : WindowAtom d => (ω,z))).aestronglyMeasurable
  have ic : Integrable C n := by
    refine (hj.norm.const_mul (V.bound + V.bound)).mono' ?_
      (ae_of_all _ fun z => V.bound_correction z.1 (Xm z.1) (j z))
    exact ((measurable_windowTransform V.measurable_correction).comp (measurable_const.prodMk measurable_id :
      Measurable fun z : WindowAtom d => (ω,z))).aestronglyMeasurable
  have atom : (∫ z in S, g z ∂n) = (∫ z, L z ∂n) + ∫ z, C z ∂n := by
    rw [← integral_indicator hS,← integral_add il ic]
    apply integral_congr_ae
    filter_upwards [J.2.1] with z he
    change X z.1 - Xm z.1 = j z at he
    by_cases hs : z ∈ S
    · have hs' : z.1 ∈ Ioc 0 T := hs
      have e := V.secant_mul_sub (show z.1 ∈ Icc 0 T from ⟨hs'.1.le,hs'.2⟩) (Xm z.1) (X z.1)
      rw [he] at e
      rw [indicator_of_mem hs]
      change V.secant z.1 (Xm z.1) (X z.1) * j z = V.linear z.1 (Xm z.1) (j z) + V.correction z.1 (Xm z.1) (j z)
      rw [e]
      simp only [WindowItoTest.linear,WindowItoTest.correction,if_pos hs',show Xm z.1 + j z = X z.1 by linarith]
      ring
    · have hs' : z.1 ∉ Ioc 0 T := hs
      simp only [L,C,windowTransform,WindowItoTest.linear,WindowItoTest.correction,ite_eq_right hs',indicator_of_notMem hs,add_zero]
  have hμ : (∫ z in S, g z ∂intensity d α) = ∫ z, L z ∂intensity d α := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    have eq : X =ᵐ[(volume : Measure ℝ)] Xm := J.2.2
    have hh : (X ∘ Prod.fst) =ᵐ[intensity d α] (Xm ∘ Prod.fst) := Measure.quasiMeasurePreserving_fst.ae_eq_comp eq
    filter_upwards [hh] with z he
    change X z.1 = Xm z.1 at he
    by_cases hs : z ∈ S
    · have hs' : z.1 ∈ Ioc 0 T := hs
      rw [indicator_of_mem hs]
      change V.secant z.1 (Xm z.1) (X z.1) * j z = V.linear z.1 (Xm z.1) (j z)
      rw [he,V.secant_self,WindowItoTest.linear,if_pos hs']
    · have hs' : z.1 ∉ Ioc 0 T := hs
      simp only [L,windowTransform,WindowItoTest.linear,ite_eq_right hs',indicator_of_notMem hs]
  change V.v T (X T) - V.v 0 (X 0) = (∫ s in Ioc 0 T, V.vs s (Xm s)) + (∫ z in S, g z ∂n) -
    (∫ z in S, g z ∂intensity d α) at h
  rw [hz,heT,atom,hμ] at h
  change V.v T (compensatedM α β a b R t T n) - V.v 0 0 =
    (∫ s in Ioc 0 T, V.vs s (Xm s)) + ((∫ z, L z ∂n) - (∫ z, L z ∂intensity d α)) + (∫ z, C z ∂n)
  linarith

end StablePAM.SectionFour
