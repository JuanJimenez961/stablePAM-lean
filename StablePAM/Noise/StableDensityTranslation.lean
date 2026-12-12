import StablePAM.Noise.StableDensityGradient

/-! Translation in total variation and the spatial gradient estimate of the stable semigroup. -/
open MeasureTheory Set Filter
open scoped Topology
namespace StablePAM

theorem stableDensity_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) : Integrable (stableDensity μ) := by
  simpa only [mul_one] using stableDensity_integrable_mul hμ ha (integrable_const (1:ℝ) (μ := μ))

theorem integral_stableDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (g : ℝ → ℝ) :
    ∫ y, g y ∂μ = ∫ y, stableDensity μ y * g y := by
  conv_lhs => rw [withDensity_stableDensity hμ ha]
  rw [integral_withDensity_eq_integral_toReal_smul ((stableDensity_continuous hμ (zero_lt_one.trans ha)).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stableDensity_nonneg hμ ha _),smul_eq_mul]

/-- The L¹ translation estimate of the stable density, with its actual derivative norm. -/
theorem integral_abs_sub_stableDensity_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (h : ℝ) :
    (∫ y, |stableDensity μ (y+h)-stableDensity μ y|) ≤ |h| * ∫ y, |deriv (stableDensity μ) y| := by
  let p := stableDensity μ
  let d := deriv p
  let V := volume.restrict (Ioc (0:ℝ) 1)
  let F := fun (t y : ℝ) => |d (y+t*h)|
  have hd : Integrable d := integrable_deriv_stableDensity hμ ha
  have hp : Integrable p := stableDensity_integrable hμ ha
  have hp' : Continuous d := by
    have e : d = fun x => -(2*absoluteFourierConstant)⁻¹ * (stableDensityJet μ 1 (-x)).re := funext (fun x => (stableDensity_hasDerivAt hμ (zero_lt_one.trans ha) x).deriv)
    rw [e]
    have H : Continuous (stableDensityJet μ 1) := continuous_iff_continuousAt.mpr (fun x => (stableDensityJet_derivative hμ (zero_lt_one.trans ha) 1 x).continuousAt)
    fun_prop
  have pDiff (y : ℝ) : p (y+h)-p y = ∫ t in Ioc 0 1, h*d (y+t*h) := by
    have H (t : ℝ) : HasDerivAt (fun v => p (y+v*h)) (h*d (y+t*h)) t := by
      have H := ((stableDensity_hasDerivAt hμ (zero_lt_one.trans ha) (y+t*h)).differentiableAt.hasDerivAt).comp t (((hasDerivAt_id t).mul_const h).const_add y)
      simpa [d,p,Function.comp_def,mul_comm] using H
    have hi : Continuous (fun t : ℝ => h*d (y+t*h)) := by fun_prop
    simpa only [intervalIntegral.integral_of_le zero_le_one,one_mul,zero_mul,add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) (hi.intervalIntegrable 0 1)).symm
  have hpF : Integrable (Function.uncurry F) (V.prod volume) := by
    have m : Measurable (Function.uncurry F) := by dsimp [F,Function.uncurry]; fun_prop
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t => ?_),?_⟩
    · change Integrable (fun y => |d (y+t*h)|) volume
      exact (measurePreserving_add_right volume (t*h)).integrable_comp_of_integrable (g := fun y => |d y|) hd.abs
    have H : Integrable (fun _ : ℝ => ∫ y, |d y|) V := integrableOn_const (by simp)
    apply H.congr
    apply ae_of_all
    intro t
    simpa only [Function.uncurry_apply_pair,F,Real.norm_of_nonneg (abs_nonneg _)] using
      (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => |d y|) (t*h)).symm
  have hT (y : ℝ) : |p (y+h)-p y| ≤ |h| * ∫ t, F t y ∂V := by
    rw [pDiff]
    apply abs_integral_le_integral_abs.trans_eq
    simp only [abs_mul,F,V,integral_const_mul]
  have htI : Integrable (fun y => |p (y+h)-p y|) :=
    ((measurePreserving_add_right volume h).integrable_comp_of_integrable hp |>.sub hp).abs
  calc
    _ ≤ ∫ y, |h| * ∫ t, F t y ∂V := integral_mono htI (hpF.integral_prod_right.const_mul _) hT
    _ = |h| * ∫ t, (∫ y, F t y) ∂V := by rw [integral_const_mul,← integral_integral_swap hpF]
    _ = _ := by
      have e (t : ℝ) : (∫ y, F t y) = ∫ y, |d y| := integral_add_right_eq_self (fun y => |d y|) (t*h)
      simp only [e,V,setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul,d,p]

/-- Displacing a uniformly bounded measurable observable, written with a translated density. -/
theorem stable_average_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hσ : 0 < σ) (g : ℝ → ℝ) (x h : ℝ) :
    (∫ y, g (x+h+σ*y) ∂μ) = ∫ y, stableDensity μ (y-h/σ)*g (x+σ*y) := by
  rw [integral_stableDensity hμ ha]
  have e := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => stableDensity μ (y-h/σ)*g (x+σ*y)) (h/σ)
  rw [← e]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [add_sub_cancel_right,show x+σ*(y+h/σ) = x+h+σ*y by field_simp; ring]

theorem stableSmooth_gradient_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hσ : 0 < σ) :
    LipschitzWith (((∫ y, |deriv (stableDensity μ) y|)/σ).toNNReal) (deriv (stableSmooth μ f σ)) := by
  let p := stableDensity μ
  let M := ∫ y, |deriv p y|
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hp := stableDensity_integrable hμ ha
  have he (v : ℝ) := (stableSmooth_space_derivative hμ ha hf hσ v).deriv
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (div_nonneg hM hσ.le)]
  let r := (a-b)/σ
  let k := fun y => deriv f (b+σ*y)
  have hk (y : ℝ) : |k y| ≤ 1 := norm_deriv_le_of_lipschitz hf
  have hm : Measurable k := (measurable_deriv _).comp (by fun_prop)
  have I (w : ℝ) : Integrable (fun y => p (y+w)*k y) := by
    have h := ((measurePreserving_add_right volume w).integrable_comp_of_integrable hp).abs
    apply h.mono' (((stableDensity_continuous hμ (zero_lt_one.trans ha)).measurable.comp (measurable_id.add_const w)).mul hm).aestronglyMeasurable
    exact ae_of_all _ (fun y => by change |p (y+w)*k y| ≤ |p (y+w)|; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hk y))
  have h0 : Integrable (fun y => p y*k y) := by simpa only [add_zero] using I 0
  have h1 : Integrable (fun y => p (y-r)*k y) := by simpa only [sub_eq_add_neg] using I (-r)
  have hTV : Integrable (fun y => |p (y-r)-p y|) :=
    (by simpa only [p,Pi.sub_apply,Function.comp_apply,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using ((measurePreserving_add_right volume (-r)).integrable_comp_of_integrable hp |>.sub hp).abs)
  have lhs : deriv (stableSmooth μ f σ) a = ∫ y, p (y-r)*k y := by
    rw [he a,show a=b+(a-b) by ring,stable_average_translate hμ ha hσ]
  rw [lhs,he b,integral_stableDensity hμ ha]
  change |(∫ y, p (y-r)*k y) - (∫ y, p y*k y)| ≤ M/σ*|a-b|
  rw [← integral_sub h1 h0]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ y, |p (y-r)-p y| := integral_mono (h1.sub h0).abs hTV (fun y => by
      change |p (y-r)*k y - p y*k y| ≤ _
      rw [← sub_mul,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hk y))
    _ ≤ |-r| * M := by simpa only [sub_eq_add_neg] using integral_abs_sub_stableDensity_translate hμ ha (-r)
    _ = _ := by dsimp only [r]; rw [abs_neg,abs_div,abs_of_pos hσ]; ring

end StablePAM
