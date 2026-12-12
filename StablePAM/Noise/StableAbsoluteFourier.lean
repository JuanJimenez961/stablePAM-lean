import StablePAM.Noise.StableWaveGenerator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fourier representation of the nonsmooth absolute-value observable. -/
open MeasureTheory Filter Set
open scoped Topology
namespace StablePAM

noncomputable def absoluteCosineKernel (x u : ℝ) : ℝ := (1-Real.cos (u*x))/u^2

lemma absoluteCosineKernel_nonneg (x u : ℝ) : 0 ≤ absoluteCosineKernel x u :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

lemma absoluteCosineKernel_small (x u : ℝ) (hu : u ≠ 0) : absoluteCosineKernel x u ≤ x^2 := by
  rw [absoluteCosineKernel]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hu)).mpr
  have he := Real.cos_two_mul_eq_one_sub (u*x/2)
  rw [show 2*(u*x/2)=u*x by ring] at he
  nlinarith [Real.sin_sq_le_sq (x := u*x/2), sq_nonneg (x*u)]

theorem integrable_absoluteCosineKernel (x : ℝ) : IntegrableOn (absoluteCosineKernel x) (Ioi 0) := by
  have hm : Measurable (absoluteCosineKernel x) := by unfold absoluteCosineKernel; fun_prop
  have h1 : IntegrableOn (absoluteCosineKernel x) (Ioc 0 1) := by
    apply (integrableOn_const (C := x^2) (by simp)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := 1))] with u hu
    rw [Real.norm_of_nonneg (absoluteCosineKernel_nonneg ..)]
    exact absoluteCosineKernel_small _ _ hu.1.ne'
  have h2 : IntegrableOn (absoluteCosineKernel x) (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).const_mul 2).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1:ℝ)))] with u hu
    have h : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (absoluteCosineKernel_nonneg ..)]
    change (1-Real.cos (u*x))/u^2 ≤ 2*u^(-2:ℝ)
    rw [Real.rpow_neg h.le,Real.rpow_two,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (u*x)]) (sq_nonneg _)
  have he : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext z; simp
  exact he ▸ h1.union h2

noncomputable def absoluteFourierConstant : ℝ := ∫ u in Ioi 0, absoluteCosineKernel 1 u

lemma absoluteFourierConstant_pos : 0 < absoluteFourierConstant := by
  apply (integral_pos_iff_support_of_nonneg (absoluteCosineKernel_nonneg 1) (integrable_absoluteCosineKernel 1)).mpr
  have sub : Ioo (Real.pi/2) Real.pi ⊆ Function.support (absoluteCosineKernel 1) := by
    intro u hu
    have h : 0 < u := (half_pos Real.pi_pos).trans hu.1
    change (1-Real.cos (u*1))/u^2 ≠ 0
    rw [mul_one]
    exact (div_pos (by linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hu.1 (by linarith [hu.2,Real.pi_pos])]) (sq_pos_of_pos h)).ne'
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (half_pos Real.pi_pos).le)),Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])

theorem absoluteCosineKernel_integral (x : ℝ) :
    (∫ u in Ioi 0, absoluteCosineKernel x u) = absoluteFourierConstant * |x| := by
  by_cases hx : x = 0
  · simp [hx,absoluteCosineKernel]
  have h := abs_pos.mpr hx
  have e (u : ℝ) : absoluteCosineKernel x u = x^2*absoluteCosineKernel 1 (|x| *u) := by
    unfold absoluteCosineKernel
    rw [mul_one,show Real.cos (|x| *u) = Real.cos (u*x) by
      rcases le_total 0 x with hp|hn
      · rw [abs_of_nonneg hp,mul_comm]
      · rw [abs_of_nonpos hn,neg_mul,Real.cos_neg,mul_comm]]
    rcases eq_or_ne u 0 with rfl|hu
    · simp
    · rw [mul_pow,sq_abs]
      field_simp
  simp_rw [e]
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ h,mul_zero,smul_eq_mul,← mul_assoc,← sq_abs]
  change |x|^2 * |x|⁻¹ * absoluteFourierConstant = _
  field_simp

lemma stable_wave_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ u x : ℝ) :
    Integrable (fun y => Complex.exp (((u*(x+σ*y):ℝ):ℂ)*Complex.I)) μ :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I _).le)

theorem smoothedAbs_fourier_aux {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (σ x : ℝ) :
    IntegrableOn (fun u => (1-(stableFourierWave μ σ u x).re)/u^2) (Ioi 0) ∧
    absoluteFourierConstant * smoothedAbs μ σ x =
      ∫ u in Ioi 0, (1-(stableFourierWave μ σ u x).re)/u^2 := by
  let F := fun (y u : ℝ) => absoluteCosineKernel (x+σ*y) u
  have hp : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable (Function.uncurry F) := by dsimp [F,Function.uncurry,absoluteCosineKernel]; fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => integrable_absoluteCosineKernel _),?_⟩
    have h0 := (stableSmooth_integrable hμ ha (f := abs) (show LipschitzWith 1 (abs : ℝ → ℝ) from lipschitzWith_one_norm) σ x).const_mul absoluteFourierConstant
    apply h0.congr
    apply ae_of_all
    intro y
    simp only [Function.uncurry_apply_pair,F,Real.norm_of_nonneg (absoluteCosineKernel_nonneg ..),absoluteCosineKernel_integral]
  have he (u : ℝ) : (∫ y, F y u ∂μ) = (1-(stableFourierWave μ σ u x).re)/u^2 := by
    unfold F absoluteCosineKernel
    rw [integral_div,integral_sub (integrable_const _) ((stable_wave_integrable μ σ u x).re.congr (ae_of_all _ fun y => Complex.exp_ofReal_mul_I_re _)),integral_const]
    simp only [probReal_univ,one_smul]
    congr 2
    rw [stableFourierWave,← RCLike.re_eq_complex_re,← integral_re (stable_wave_integrable μ σ u x)]
    exact integral_congr_ae (ae_of_all _ fun y => (Complex.exp_ofReal_mul_I_re _).symm)
  refine ⟨hp.integral_prod_right.congr (ae_of_all _ he),?_⟩
  calc
    _ = ∫ y, (∫ u in Ioi 0, F y u) ∂μ := by simp only [F,absoluteCosineKernel_integral,integral_const_mul,smoothedAbs]
    _ = ∫ u in Ioi 0, ∫ y, F y u ∂μ := integral_integral_swap hp
    _ = _ := by simp only [he]

end StablePAM
