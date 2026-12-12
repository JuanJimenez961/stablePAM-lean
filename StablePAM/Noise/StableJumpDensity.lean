import StablePAM.Noise.StableDensityTranslation
import StablePAM.Comparison.ComparisonMarks

/-! The generator of stable smoothing acts on the bounded a.e. test derivative through an L¹ density. -/
open MeasureTheory Filter Set
open scoped Topology
namespace StablePAM

noncomputable def stableJumpSlice (μ : Measure ℝ) (σ : ℝ) (q : ℝ × ℝ) (y : ℝ) : ℝ :=
  q.1 * (stableDensity μ (y-q.2*q.1/σ)-stableDensity μ y)

noncomputable def stableJumpDerivativeDensity (μ : Measure ℝ) (α σ y : ℝ) : ℝ :=
  ∫ q : ℝ × ℝ, stableJumpSlice μ σ q y ∂(levyMeasure α).prod (volume.restrict (Ioc 0 1))

attribute [local irreducible] stableDensity levyMeasure

private lemma integrable_translate_difference {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (r : ℝ) :
    Integrable (fun y => stableDensity μ (y-r)-stableDensity μ y) := by
  let p := stableDensity μ
  have hp : Integrable p := stableDensity_integrable hμ ha
  have H : Integrable (fun y => p (y+(-r))) := (measurePreserving_add_right volume (-r)).integrable_comp_of_integrable (g := p) hp
  change Integrable (fun y => p (y-r)-p y)
  rw [show (fun y => p (y-r)-p y) = (fun y => p (y+(-r)))-p from funext fun y => by simp [sub_eq_add_neg]]
  exact H.sub hp

theorem integrable_stableJumpSlice {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hσ : 0 < σ) :
    Integrable (Function.uncurry (stableJumpSlice μ σ))
      (((levyMeasure α).prod (volume.restrict (Ioc 0 1))).prod volume) := by
  let p := stableDensity μ
  let V := volume.restrict (Ioc (0:ℝ) 1)
  let N := (levyMeasure α).prod V
  let M := ∫ y, |deriv p y|
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hp := stableDensity_integrable hμ ha
  have hpc := stableDensity_continuous hμ (zero_lt_one.trans ha)
  have hnn := stableDensity_nonneg hμ ha
  have mass : ∫ y, p y = 1 := by
    simpa only [p,mul_one,integral_const,probReal_univ,one_smul] using (integral_stableDensity hμ ha (fun _ => 1)).symm
  have mm : Measurable (Function.uncurry (stableJumpSlice μ σ)) := by
    change Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1*(stableDensity μ (q.2-q.1.2*q.1.1/σ)-stableDensity μ q.2))
    fun_prop
  have ht (q : ℝ × ℝ) : Integrable (stableJumpSlice μ σ q) :=
    (integrable_translate_difference hμ ha (q.2*q.1/σ)).const_mul _
  have bound (z t : ℝ) (hz : 0 < z) (ht : t ∈ Ioc 0 1) :
      (∫ y, ‖stableJumpSlice μ σ (z,t) y‖) ≤ z * min 2 ((M/σ)*z) := by
    let r := t*z/σ
    have hr : 0 ≤ r := div_nonneg (mul_nonneg ht.1.le hz.le) hσ.le
    have hpT : Integrable (fun y => p (y+(-r))) := (measurePreserving_add_right volume (-r)).integrable_comp_of_integrable (g := p) hp
    have hT : (∫ y, |p (y-r)-p y|) ≤ 2 := by
      have he := integral_mono (integrable_translate_difference hμ ha r).abs (hpT.add hp)
        (fun y => by change |p (y-r)-p y| ≤ p (y+(-r))+p y; rw [← sub_eq_add_neg]; exact abs_le.mpr ⟨by linarith [hnn (y-r)],by linarith [hnn y]⟩)
      have mT : ∫ y, p (y+(-r)) = ∫ y, p y := integral_add_right_eq_self p (-r)
      change (∫ y, |p (y-r)-p y|) ≤ ∫ y, p (y+(-r))+p y at he
      rw [integral_add hpT hp,mT,mass] at he
      exact he.trans_eq (by norm_num)
    have hS : (∫ y, |p (y-r)-p y|) ≤ (M/σ)*z := by
      have H := integral_abs_sub_stableDensity_translate hμ ha (-r)
      change (∫ y, |p (y+(-r))-p y|) ≤ |-r| * M at H
      rw [abs_neg,abs_of_nonneg hr] at H
      apply H.trans
      calc
        r*M ≤ (1*z/σ)*M := by dsimp [r]; gcongr; exact ht.2
        _ = _ := by ring
    simp only [stableJumpSlice,Real.norm_eq_abs,abs_mul,abs_of_pos hz,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_min hT hS) hz.le
  change Integrable _ (N.prod volume)
  apply (integrable_prod_iff mm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ ht,?_⟩
  have : IsFiniteMeasure V := ⟨by simp [V]⟩
  have hi : Integrable (fun q : ℝ × ℝ => q.1*min 2 ((M/σ)*q.1)) N :=
    (integrable_mark_min ha ha2 (by norm_num : (0:ℝ) ≤ 2) (div_nonneg hM hσ.le)).comp_fst V
  apply hi.mono' mm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := levyMeasure α) (ν := V)).tendsto_ae (ae_pos_levyMeasure α)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := levyMeasure α) (ν := V)).tendsto_ae (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := 1)))
  filter_upwards [h1,h2] with q hz ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact bound q.1 q.2 hz ht

theorem integrable_stableJumpDerivativeDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hσ : 0 < σ) :
    Integrable (stableJumpDerivativeDensity μ α σ) :=
  (integrable_stableJumpSlice hμ ha ha2 hσ).integral_prod_right


/-- The generator of every stable-smoothed Lipschitz function is the integral of its original
bounded derivative against one and the same absolutely integrable spatial kernel. -/
theorem oneSidedGenerator_eq_stableJumpDerivativeDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α σ : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    oneSidedGenerator α (stableSmooth μ f σ) x = ∫ y, stableJumpDerivativeDensity μ α σ y * deriv f (x+σ*y) := by
  let v := stableSmooth μ f σ
  let g := fun y => deriv f (x+σ*y)
  let p := stableDensity μ
  let V := volume.restrict (Ioc (0:ℝ) 1)
  let N := (levyMeasure α).prod V
  let J := stableJumpSlice μ σ
  let H := fun (q : ℝ × ℝ) y => J q y*g y
  have hL (y : ℝ) : |g y| ≤ 1 := norm_deriv_le_of_lipschitz hf
  have hm : Measurable g := (measurable_deriv f).comp (measurable_const.add (measurable_const.mul measurable_id))
  have hpc := stableDensity_continuous hμ (zero_lt_one.trans ha)
  have hme : Measurable (Function.uncurry H) := by
    change Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1*(stableDensity μ (q.2-q.1.2*q.1.1/σ)-stableDensity μ q.2))*g q.2)
    fun_prop
  have hI : Integrable (Function.uncurry H) (N.prod volume) :=
    (integrable_stableJumpSlice hμ ha ha2 hσ).norm.mono' hme.aestronglyMeasurable (ae_of_all _ fun q => by
      change |J q.1 q.2*g q.2| ≤ |J q.1 q.2|
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hL q.2))
  have D (u : ℝ) : HasDerivAt v (deriv v u) u := (stableSmooth_space_derivative hμ ha hf hσ u).differentiableAt.hasDerivAt
  have hdc : Continuous (deriv v) := (stableSmooth_gradient_lipschitz hμ ha hf hσ).continuous
  have I (r : ℝ) : Integrable (fun y => p (y-r)*g y) := by
    have hp := (measurePreserving_add_right volume (-r)).integrable_comp_of_integrable (g := p) (stableDensity_integrable hμ ha)
    apply hp.abs.mono' ((hpc.measurable.comp (measurable_id.sub_const r)).mul hm).aestronglyMeasurable
    apply ae_of_all
    intro y
    change |p (y-r)*g y| ≤ |p (y+(-r))|
    rw [abs_mul,← sub_eq_add_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (hL y)
  have I0 : Integrable (fun y => p y*g y) := by simpa only [sub_zero] using I 0
  have dq (z t : ℝ) : z*(deriv v (x+t*z)-deriv v x) = ∫ y, H (z,t) y := by
    rw [(stableSmooth_space_derivative hμ ha hf hσ (x+t*z)).deriv,(stableSmooth_space_derivative hμ ha hf hσ x).deriv,
      stable_average_translate hμ ha hσ,integral_stableDensity hμ ha]
    change z*((∫ y, p (y-t*z/σ)*g y)-(∫ y, p y*g y)) = _
    rw [← integral_sub (I _) I0,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    change z*(p (y-t*z/σ)*g y-p y*g y) = (z*(p (y-t*z/σ)-p y))*g y
    ring
  have increment (z : ℝ) : v (x+z)-v x-z*deriv v x = ∫ t, (∫ y, H (z,t) y) ∂V := by
    have hdiff (t : ℝ) : HasDerivAt (fun t => v (x+t*z)-t*(z*deriv v x)) (z*(deriv v (x+t*z)-deriv v x)) t := by
      have h := ((D (x+t*z)).comp t (((hasDerivAt_id t).mul_const z).const_add x)).sub ((hasDerivAt_id t).mul_const (z*deriv v x))
      apply h.congr_deriv
      ring
    have hice : Continuous (fun t : ℝ => z*(deriv v (x+t*z)-deriv v x)) := by fun_prop
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t) (hice.intervalIntegrable 0 1)
    simp only [one_mul,zero_mul,add_zero,sub_zero,intervalIntegral.integral_of_le zero_le_one,dq] at e
    change _ = ∫ t in Ioc 0 1, (∫ y, H (z,t) y)
    rw [e]; ring
  unfold oneSidedGenerator
  change (∫ z, v (x+z)-v x-z*deriv v x ∂levyMeasure α) = _
  simp_rw [increment]
  rw [← integral_prod (fun q : ℝ × ℝ => ∫ y, H q y) hI.integral_prod_left]
  rw [integral_integral_swap hI]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∫ q, J q y * g y ∂N) = (∫ q, J q y ∂N)*g y
  exact integral_mul_const ..

end StablePAM
