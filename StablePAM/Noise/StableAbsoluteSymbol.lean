import StablePAM.Noise.StableAbsoluteFourier

/-! Absolute integrability estimates for interchanging the stable jump and Fourier integrals. -/
open MeasureTheory Filter Set
open scoped Topology
namespace StablePAM

lemma stableFourierWave_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ x : ℝ) :
    Measurable fun u => stableFourierWave μ σ u x := by
  let F := fun (q : ℝ × ℝ) => Complex.exp (((q.1*(x+σ*q.2):ℝ):ℂ)*Complex.I)
  have hm : Measurable F := by unfold F; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma stableFourierWave_norm {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ} (hμ : IsStandardStableLaw α μ)
    (hσ : 0 < σ) {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    ‖stableFourierWave μ σ u x‖ = Real.exp (-(σ^α)*u^α) := by
  rw [stableFourierWave_eq hμ hσ,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_exp]
  congr 1
  simp only [standardStableExponent,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.neg_re,Complex.I_re,mul_zero,zero_sub,neg_zero,add_zero,abs_of_nonneg hu,mul_neg,neg_mul]

lemma standardStableExponent_norm_le (α : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖standardStableExponent α u‖ ≤ (1+|Real.tan (Real.pi*α/2)|) * u^α := by
  unfold standardStableExponent
  apply (norm_add_le _ _).trans
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,abs_of_pos hu,Real.sign_of_pos hu,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu.le α)]
  exact le_of_eq (by ring)

/-- The compensated plane wave at one scalar argument. -/
noncomputable def compensatedWave (w : ℝ) : ℂ :=
  Complex.exp ((w:ℂ)*Complex.I)-1-(w:ℂ)*Complex.I

lemma compensatedWave_integrable {α : ℝ} (ha : 1 < α) (ha2 : α < 2) (u : ℝ) :
    Integrable (fun z => compensatedWave (u*z)) (levyMeasure α) :=
  integrable_stable_jump_char ha ha2 u

lemma compensatedWave_norm_integral {α u : ℝ} (ha : 0 ≤ α) (hu : 0 < u) :
    (∫ z, ‖compensatedWave (u*z)‖ ∂levyMeasure α) = u^α * ∫ z, ‖compensatedWave z‖ ∂levyMeasure α := by
  exact integral_levy_dilate ha hu (f := fun z => ‖compensatedWave z‖) (by unfold compensatedWave; fun_prop)

lemma stableWave_power_div_sq (α : ℝ) {u : ℝ} (hu : 0 < u) : u^α/u^2 = u^(α-2) := by
  rw [Real.rpow_sub hu,Real.rpow_two]

/-- Integral of the absolute Fourier/jump product on positive frequencies; its singularity at
zero is u^(α−2), and the stable wave provides exponential damping at infinity. -/
theorem integrable_stableFourierWave_jump {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun q : ℝ × ℝ => stableFourierWave μ σ q.1 x * compensatedWave (q.1*q.2) / ((q.1^2:ℝ):ℂ))
      ((volume.restrict (Ioi 0)).prod (levyMeasure α)) := by
  let W := fun u => stableFourierWave μ σ u x
  let V := fun (q : ℝ × ℝ) => W q.1 * compensatedWave (q.1*q.2) / ((q.1^2:ℝ):ℂ)
  have hmW : Measurable W := stableFourierWave_measurable ..
  have hm : Measurable V := by unfold V compensatedWave; fun_prop
  change Integrable V _
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun u => ((compensatedWave_integrable ha ha2 u).const_mul (W u)).div_const ((u^2:ℝ):ℂ)
  · let K := ∫ z, ‖compensatedWave z‖ ∂levyMeasure α
    have ha0 := zero_lt_one.trans ha
    have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < α-2) ha0 (Real.rpow_pos_of_pos hσ α)).const_mul K
    apply hi.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    simp only [V,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),integral_div,integral_const_mul,
      compensatedWave_norm_integral ha0.le hu,W,stableFourierWave_norm hμ hσ hu.le]
    rw [← stableWave_power_div_sq α hu]
    dsimp [K]
    ring

lemma stableFourierWave_im_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
    (ha : 1 < α) (σ x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |(stableFourierWave μ σ u x).im| ≤ u*(|x|+|σ| *(∫ y, |y| ∂μ)) := by
  let F := fun y : ℝ => Complex.exp (((u*(x+σ*y):ℝ):ℂ)*Complex.I)
  have hi : Integrable F μ := stable_wave_integrable μ σ u x
  have hy := (integrable_id_of_standardStableLaw hμ ha).abs
  have hB := ((integrable_const (|x|) (μ := μ)).add (hy.const_mul |σ|)).const_mul u
  change |(∫ y, F y ∂μ).im| ≤ _
  rw [← RCLike.im_eq_complex_im,← integral_im hi]
  calc
    _ ≤ ∫ y, |(F y).im| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, u*(|x|+|σ| * |y|) ∂μ := by
      apply integral_mono hi.im.abs hB
      intro y
      dsimp [F]
      rw [Complex.exp_ofReal_mul_I_im]
      apply Real.abs_sin_le_abs.trans
      rw [abs_mul,abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (by simpa [abs_mul] using abs_add_le x (σ*y)) hu
    _ = _ := by rw [integral_const_mul,integral_add (integrable_const _) (hy.const_mul _),integral_const,integral_const_mul]; simp

end StablePAM
