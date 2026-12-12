import StablePAM.Comparison.ComparisonGeneratorEnvelope

/-! Commuting the stable generator with an independent increment, and a total-variation
Lipschitz estimate for the averaging operator applied to bounded measurable observables. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal
namespace StablePAM
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}

theorem jumpRemainder_stableSmooth (hμ : IsStandardStableLaw α μ) (ha : 1 < α) {g : ℝ → ℝ}
    (hg : LipschitzWith 1 g) (hs : 0 < σ) (x z : ℝ) :
    jumpRemainder (stableSmooth μ g σ) x z =
      ∫ y, jumpRemainder g (x+σ*y) z ∂μ := by
  have hD : Integrable (fun y => deriv g (x+σ*y)) μ := by
    apply (integrable_const (1:ℝ)).mono' (((measurable_deriv g).comp (by fun_prop)).aestronglyMeasurable)
    exact ae_of_all _ fun _ => norm_deriv_le_of_lipschitz hg
  unfold jumpRemainder
  rw [(stableSmooth_space_derivative hμ ha hg hs x).deriv]
  unfold stableSmooth
  have hi : Integrable (fun y => g (x+z+σ*y)-g (x+σ*y)) μ :=
    (stableSmooth_integrable hμ ha hg σ (x+z)).sub (stableSmooth_integrable hμ ha hg σ x)
  rw [← integral_const_mul,← integral_sub (stableSmooth_integrable hμ ha hg σ (x+z)) (stableSmooth_integrable hμ ha hg σ x),
    ← integral_sub hi (hD.const_mul z)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp; rw [show x+z+σ*y = x+σ*y+z by ring]

theorem generator_commutes_stableSmooth (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hd : Differentiable ℝ g) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv g)) (hs : 0 < σ) (x : ℝ) :
    oneSidedGenerator α (stableSmooth μ g σ) x = stableSmooth μ (oneSidedGenerator α g) σ x := by
  let F := fun z y => jumpRemainder g (x+σ*y) z
  have hm : Measurable (uncurry F) := by
    have hm := hg.continuous.measurable
    have hmd := (measurable_deriv g)
    dsimp only [F,uncurry,jumpRemainder]
    fun_prop
  have hF : Integrable (uncurry F) ((levyMeasure α).prod μ) := by
    apply ((integrable_mark_min ha ha2 (by norm_num : 0 ≤ (2:ℝ)) (show 0 ≤ (L:ℝ)/2 by positivity)).comp_fst μ).mono' hm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_pos_levyMeasure α)] with v hv
    exact jump_majorant hg hd hL _ hv
  change (∫ z, jumpRemainder (stableSmooth μ g σ) x z ∂levyMeasure α) = _
  simp only [jumpRemainder_stableSmooth hμ ha hg hs]
  exact integral_integral_swap (f := F) hF

/-- Stable averaging of a bounded measurable observable has a Lipschitz constant controlled
by its uniform bound and the L¹ norm of the derivative of the stable density. -/
theorem stableSmooth_bounded_lipschitz (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hs : 0 < σ)
    {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, ‖g y‖ ≤ B) :
    LipschitzWith ((B*(∫ y, |deriv (stableDensity μ) y|)/σ).toNNReal) (stableSmooth μ g σ) := by
  let p := stableDensity μ
  let M := ∫ y, |deriv p y|
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hp := stableDensity_integrable hμ ha
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (div_nonneg (mul_nonneg hB hM) hs.le)]
  let r := (a-b)/σ
  let k := fun y => g (b+σ*y)
  have hm : Measurable k := hg.comp (by fun_prop)
  have I (w : ℝ) : Integrable (fun y => p (y+w)*k y) := by
    have h := ((measurePreserving_add_right volume w).integrable_comp_of_integrable hp).abs
    apply (h.mul_const B).mono' (((stableDensity_continuous hμ (zero_lt_one.trans ha)).measurable.comp
      (measurable_id.add_const w)).mul hm).aestronglyMeasurable
    exact ae_of_all _ fun y => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  have h0 : Integrable (fun y => p y*k y) := by simpa only [add_zero] using I 0
  have h1 : Integrable (fun y => p (y-r)*k y) := by simpa only [sub_eq_add_neg] using I (-r)
  have hTV : Integrable (fun y => |p (y-r)-p y|) := by
    simpa only [p,Pi.sub_apply,Function.comp_apply,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using
      ((measurePreserving_add_right volume (-r)).integrable_comp_of_integrable hp |>.sub hp).abs
  have e : stableSmooth μ g σ a = ∫ y, p (y-r)*k y := by
    unfold stableSmooth
    rw [show a=b+(a-b) by ring,stable_average_translate hμ ha hs]
  rw [e,stableSmooth,integral_stableDensity hμ ha]
  change |(∫ y, p (y-r)*k y) - (∫ y, p y*k y)| ≤ B*M/σ*|a-b|
  rw [← integral_sub h1 h0]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ y, |p (y-r)-p y| * B := integral_mono (h1.sub h0).abs (hTV.mul_const B) (fun y => by
      change |p (y-r)*k y - p y*k y| ≤ _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
    _ ≤ (|-r| * M)*B := by
      rw [integral_mul_const]
      apply mul_le_mul_of_nonneg_right _ hB
      simpa only [sub_eq_add_neg] using integral_abs_sub_stableDensity_translate hμ ha (-r)
    _ = _ := by dsimp only [r]; rw [abs_neg,abs_div,abs_of_pos hs]; ring

end StablePAM
