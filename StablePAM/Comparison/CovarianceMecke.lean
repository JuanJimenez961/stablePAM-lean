import StablePAM.Moments.CenteredMoments
import StablePAM.Comparison.RetainedCutoffM

/-! The add-one covariance identity for a finite-first-moment compensated convolution. -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [SFinite P]
  {μ : Measure (Atom X)} [SFinite μ]

/-- Duality between the compensated integral and insertion of a point, tested
against an arbitrary bounded configuration observable. -/
theorem compInt_mul_observable (hN : SatisfiesMecke N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hint : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P) ≠ ∞)
    (H : Measure (Atom X) → ℝ) (hH : Measurable fun ω => H (N ω))
    (hD : Measurable fun v : Atom X × Ω => H (N v.2 + Measure.dirac v.1))
    {B : ℝ} (hB : ∀ m, |H m| ≤ B) :
    (∫ ω, compInt G μ (N ω) * H (N ω) ∂P) =
      ∫ z, ∫ ω, G z (N ω) * (H (N ω + Measure.dirac z) - H (N ω)) ∂P ∂μ := by
  let M := meckeOn_of_satisfiesMecke hN univ
  let F := fun z m => G z m * H m
  let A := fun v : Atom X × Ω => G v.1 (N v.2)
  let D := fun v : Atom X × Ω => F v.1 (N v.2 + Measure.dirac v.1)
  let E := fun v : Atom X × Ω => F v.1 (N v.2)
  have hA : Measurable A := measurable_comp_kernel hG
  have hd (v : Atom X × Ω) : D v = A v * H (N v.2 + Measure.dirac v.1) := by
    simp only [D,F,A,hp _ _ _ le_rfl]
  have hDm : Measurable D := by simp_rw [funext hd]; exact hA.mul hD
  have hEm : Measurable E := hA.mul (hH.comp measurable_snd)
  have hIl : Integrable A (μ.prod P) := by
    refine ⟨hA.aestronglyMeasurable,?_⟩
    change (∫⁻ v, ‖A v‖ₑ ∂μ.prod P) < ∞
    rw [lintegral_prod _ hA.eNorm.aemeasurable,lintegral_lintegral_swap hA.eNorm.aemeasurable]
    exact hint.lt_top
  have hDI : Integrable D (μ.prod P) := by
    refine (hIl.norm.mul_const B).mono' hDm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [hd,norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hEI : Integrable E (μ.prod P) :=
    (hIl.norm.mul_const B).mono' hEm.aestronglyMeasurable (ae_of_all _ fun v => by
      change ‖A v * H (N v.2)‖ ≤ ‖A v‖*B
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  have hatom := lintegral_enorm_mecke (N := N) M hG (by simp) hp
  have hFI : (∫⁻ ω, ∫⁻ z, ‖F z (N ω)‖ₑ ∂N ω ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal B * (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂N ω ∂P))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hatom.trans_ne hint))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono; intro ω
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono; intro z
    simp only [F,enorm_mul,Real.eNorm_eq_ofReal_abs (H (N ω))]
    rw [mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hB _)) le_rfl
  have hAtomI := integrable_integral_kernel (Q := P) (κ := N) (f := fun ω z => F z (N ω))
    (hEm.comp measurable_swap) hFI
  have he : (fun ω => compInt G μ (N ω) * H (N ω)) = fun ω =>
      (∫ z, F z (N ω) ∂N ω) - ∫ z, F z (N ω) ∂μ := by
    funext ω
    simp only [compInt,F,integral_mul_const,sub_mul]
  rw [he,integral_sub hAtomI hEI.integral_prod_right,
    integral_integral_mecke (F := F) M hEm hDm (by simp) hFI]
  change (∫ z, ∫ ω, D (z,ω) ∂P ∂μ) - (∫ ω, ∫ z, E (z,ω) ∂μ ∂P) = _
  rw [← integral_prod _ hDI,← integral_prod_symm E hEI,← integral_sub hDI hEI]
  rw [integral_prod (fun v => D v - E v) (hDI.sub hEI)]
  apply integral_congr_ae; apply ae_of_all; intro z
  apply integral_congr_ae; apply ae_of_all; intro ω
  simp only [Pi.sub_apply,hd,E,F,A,mul_sub]
end StablePAM
