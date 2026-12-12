import StablePAM.Solution.MildLocalized
import StablePAM.Solution.PredictableField
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- The compensated cutoff convolution evaluated directly with the jointly predictable process. -/
noncomputable def predictableCutoffConvolution (N : Kernel Ω (Atom (Fin d → ℝ)))
    (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (ω : Ω) : ℝ :=
  let G := fun z : Atom (Fin d → ℝ) => linkR (weightTop β a) q z *
    predictableSolution α β N (z.1.toNNReal,ω) z.2.1
  (∫ z, G z ∂N ω) - ∫ z, G z ∂intensity d α

/-- The cutoff definitions agree on one event for every threshold and endpoint. -/
theorem ae_predictableCutoffConvolution_eq (hN : SatisfiesMecke N P (intensity d α)) :
    ∀ᵐ ω ∂P, ∀ a q, predictableCutoffConvolution N α β a q ω =
      compInt (Gmild α β a q) (intensity d α) (N ω) := by
  filter_upwards [ae_predictableSolution_eq_uStar (β := β) hN] with ω hω
  intro a q
  have he (z : Atom (Fin d → ℝ)) : linkR (weightTop β a) q z *
      predictableSolution α β N (z.1.toNNReal,ω) z.2.1 = Gmild α β a q z (N ω) := by
    by_cases ht : 0 ≤ z.1
    · simp only [Gmild,hω,Real.coe_toNNReal _ ht]
    · simp [Gmild,linkR,link,show ¬0 < z.1 from fun h => ht h.le]
  simp only [predictableCutoffConvolution,compInt,he]

/-- The Poisson stochastic convolution at a fixed endpoint is the unique random variable
modulo almost-sure equality obtained from all positive real mark cutoffs. Adding that
integral to the initial condition gives the jointly predictable solution. -/
theorem exists_unique_poisson_mild_integral (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β)
    (t : ℝ≥0) (x : Fin d → ℝ) :
    (∃! I : Ω →ₘ[P] ℝ, TendstoInMeasure P
      (fun a => predictableCutoffConvolution N α β a (t,x)) (𝓝[>] 0) I) ∧
    ∀ I : Ω →ₘ[P] ℝ, TendstoInMeasure P (fun a => predictableCutoffConvolution N α β a (t,x))
      (𝓝[>] 0) I → ∀ᵐ ω ∂P, predictableSolution α β N (t,ω) x = 1 + I ω := by
  let U := fun ω => solLimit N α β P (t,x) ω - 1
  have hU : AEStronglyMeasurable U P :=
    (integrable_seqLimit hN hα hβ invLevel_pos invLevel_anti t.2).aestronglyMeasurable.sub
      aestronglyMeasurable_const
  let J : Ω →ₘ[P] ℝ := AEEqFun.mk U hU
  have eJ : (J : Ω → ℝ) =ᵐ[P] U := AEEqFun.coeFn_mk _ _
  have hc := tendstoInMeasure_mild_unconditional hN hα hα2 hd hβ (q := ((t:ℝ),x)) t.2
  have hc' : TendstoInMeasure P (fun a => predictableCutoffConvolution N α β a (t,x)) (𝓝[>] 0) J :=
    hc.congr (fun a => (ae_predictableCutoffConvolution_eq hN).mono fun ω h => (h a (t,x)).symm) eJ.symm
  refine ⟨⟨J,hc',fun I hI => AEEqFun.ext (tendstoInMeasure_ae_unique hI hc')⟩,?_⟩
  intro I hI
  filter_upwards [(tendstoInMeasure_ae_unique hI hc').trans eJ,ae_predictableSolution_eq hN hα hβ t x]
    with ω h₁ h₂
  dsimp [U] at h₁
  linarith
end StablePAM
