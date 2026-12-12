import StablePAM.Blocks.ThinSetTools

/-! Weighted spatial integration of fields of uniformly bounded first absolute moment. -/
open MeasureTheory ProbabilityTheory Set Function
namespace StablePAM

lemma weighted_field_integrable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [SFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : X → Ω → ℝ} (hF : Measurable (uncurry F)) (hI : ∀ x, Integrable (F x) P)
    {C : ℝ} (hC : ∀ x, (∫ ω, |F x ω| ∂P) ≤ C) {g : X → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun z : X × Ω => g z.1 * F z.1 z.2) (μ.prod P) := by
  have hm : Measurable (fun z : X × Ω => g z.1 * F z.1 z.2) := (hg.comp measurable_fst).mul hF
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => (hI x).const_mul (g x), (hi.abs.mul_const C).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
  simp only [Real.norm_eq_abs,abs_mul,integral_const_mul,abs_of_nonneg (abs_nonneg _),abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

lemma spatial_mean_abs_difference_le {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [SFinite μ] {P : Measure Ω} [SFinite P] {F G : X → Ω → ℝ}
    (hF : Integrable (uncurry F) (μ.prod P)) (hG : Integrable (uncurry G) (μ.prod P)) :
    (∫ ω, |(∫ x, F x ω ∂μ) - ∫ x, G x ω ∂μ| ∂P) ≤ ∫ x, ∫ ω, |F x ω-G x ω| ∂P ∂μ := by
  have hD : Integrable (uncurry (fun x ω => |F x ω-G x ω|)) (μ.prod P) := (hF.sub hG).abs
  apply (integral_mono_ae (hF.integral_prod_right.sub hG.integral_prod_right).abs hD.integral_prod_right ?_).trans_eq (integral_integral_swap hD).symm
  filter_upwards [hF.prod_left_ae,hG.prod_left_ae] with ω hf hg
  change |(∫ x, F x ω ∂μ) - ∫ x, G x ω ∂μ| ≤ ∫ x, |F x ω-G x ω| ∂μ
  rw [← integral_sub (f := fun x => F x ω) (g := fun x => G x ω) hf hg]
  exact abs_integral_le_integral_abs

/-- A nonnegative field of mean at most one is integrably centered about one,
with uniform first absolute moment at most two. -/
lemma centered_field_L1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hi : Integrable F P) (hpos : ∀ ω, 0 ≤ F ω) (hmean : (∫ ω, F ω ∂P) ≤ 1) :
    (∫ ω, |F ω-1| ∂P) ≤ 2 := by
  calc
    _ ≤ ∫ ω, F ω + 1 ∂P := by
      apply integral_mono (hi.sub (integrable_const _)).abs (hi.add (integrable_const _)); intro ω
      simpa [abs_of_nonneg (hpos ω)] using (abs_sub (F ω) 1)
    _ ≤ _ := by rw [integral_add hi (integrable_const _)]; simp; linarith

end StablePAM
