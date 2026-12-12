import PoissonRM.Transport
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Independent superposition of two Poisson kernels and the law of a
configuration split into two disjoint parts. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace ProbabilityTheory
variable {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
  {P : Measure A} {Q : Measure B} [SFinite P] [SFinite Q]
  {μ ν : Measure S} [SFinite μ] [SFinite ν]
  {M : Kernel A S} [IsSFiniteKernel M] {N : Kernel B S} [IsSFiniteKernel N]

/-- On independent copies of the two sampling spaces the sum of the two
configurations satisfies the Mecke equation with the sum intensity. -/
theorem satisfiesMecke_independent_add (hM : SatisfiesMecke M P μ) (hN : SatisfiesMecke N Q ν) :
    SatisfiesMecke (M.comap Prod.fst measurable_fst + N.comap Prod.snd measurable_snd)
      (P.prod Q) (μ+ν) := by
  constructor
  intro F hF hF'
  simp only [add_apply,Kernel.comap_apply] at hF hF' ⊢
  let f := fun (v : A × B) (s : S) => F s (M v.1 + N v.2)
  let g := fun (s : S) (v : A × B) => F s (M v.1 + N v.2 + Measure.dirac s)
  have hfs := hF.comp (measurable_swap : Measurable (Prod.swap : (A × B) × S → _))
  have h1 : Measurable (fun v : A × B => ∫⁻ s, f v s ∂M v.1) := by
    simpa only [f,Function.comp_def,Prod.swap,Kernel.comap_apply] using hfs.lintegral_kernel_prod_right' (κ := M.comap Prod.fst measurable_fst)
  have h2 : Measurable (fun v : A × B => ∫⁻ s, f v s ∂N v.2) := by
    simpa only [f,Function.comp_def,Prod.swap,Kernel.comap_apply] using hfs.lintegral_kernel_prod_right' (κ := N.comap Prod.snd measurable_snd)
  have hg (s : S) : Measurable (g s) := hF'.comp (measurable_const.prodMk measurable_id)
  have hB (b : B) : (∫⁻ a, ∫⁻ s, f (a,b) s ∂M a ∂P) = ∫⁻ s, ∫⁻ a, g s (a,b) ∂P ∂μ := by
    have hm := hF.comp (by fun_prop : Measurable (fun v : S × A => (v.1,(v.2,b))))
    have hm' := hF'.comp (by fun_prop : Measurable (fun v : S × A => (v.1,(v.2,b))))
    have he := hM.mecke (fun s m => F s (m + N b)) hm (by
      simpa only [Function.comp_def,add_right_comm _ (Measure.dirac _)] using hm')
    simpa only [f,g,add_right_comm _ (Measure.dirac _)] using he
  have hA (a : A) : (∫⁻ b, ∫⁻ s, f (a,b) s ∂N b ∂Q) = ∫⁻ s, ∫⁻ b, g s (a,b) ∂Q ∂ν := by
    have hm := hF.comp (by fun_prop : Measurable (fun v : S × B => (v.1,(a,v.2))))
    have hm' := hF'.comp (by fun_prop : Measurable (fun v : S × B => (v.1,(a,v.2))))
    have he := hN.mecke (fun s m => F s (M a + m)) hm (by simpa only [Function.comp_def,add_assoc] using hm')
    simpa only [f,g,add_assoc] using he
  simp_rw [lintegral_add_measure]
  change (∫⁻ v, (∫⁻ s, f v s ∂M v.1) + ∫⁻ s, f v s ∂N v.2 ∂P.prod Q) = _
  rw [lintegral_add_left h1,lintegral_prod_symm _ h1.aemeasurable,lintegral_prod _ h2.aemeasurable]
  simp_rw [hB,hA]
  have h3 := hF'.comp (by fun_prop : Measurable (fun v : (B × S) × A => (v.1.2,(v.2,v.1.1))))
  have h4 := hF'.comp (by fun_prop : Measurable (fun v : (A × S) × B => (v.1.2,(v.1.1,v.2))))
  have h3' : Measurable (fun v : B × S => ∫⁻ a, g v.2 (a,v.1) ∂P) := h3.lintegral_prod_right'
  have h4' : Measurable (fun v : A × S => ∫⁻ b, g v.2 (v.1,b) ∂Q) := h4.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun b s => ∫⁻ a, g s (a,b) ∂P) (μ := Q) (ν := μ) h3'.aemeasurable,
    lintegral_lintegral_swap (f := fun a s => ∫⁻ b, g s (a,b) ∂Q) (μ := P) (ν := ν) h4'.aemeasurable]
  exact congrArg₂ (·+·) (lintegral_congr fun s => (lintegral_prod_symm _ (hg s).aemeasurable).symm)
    (lintegral_congr fun s => (lintegral_prod _ (hg s).aemeasurable).symm)

end ProbabilityTheory
