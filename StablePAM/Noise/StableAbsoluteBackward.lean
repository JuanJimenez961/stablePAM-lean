import StablePAM.Noise.StableAbsoluteDerivatives

/-! The backward stable jump-generator equation for the manuscript's nonsmooth lower test. -/
open MeasureTheory Set
namespace StablePAM

/-- The one-sided compensated generator of the smoothed absolute value as an integral of its
Fourier modes. The Fourier and jump integrations are absolutely interchangeable. -/
theorem smoothedAbs_fourier_generator {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hσ : 0 < σ) (x : ℝ) :
    absoluteFourierConstant * oneSidedGenerator α (smoothedAbs μ σ) x =
      -(∫ u in Ioi 0, ((((stableNormalization α:ℝ):ℂ)*standardStableExponent α u)*
        stableFourierWave μ σ u x).re/u^2) := by
  let A := absoluteFourierConstant
  let f := smoothedAbs μ σ
  let W := fun v u => stableFourierWave μ σ u v
  let V := volume.restrict (Ioi (0:ℝ))
  let J := fun (u z : ℝ) => -(W x u * compensatedWave (u*z)).re/u^2
  let F := fun v u => (1-(W v u).re)/u^2
  let D := fun u => (W x u).im/u
  have hass (v : ℝ) : Integrable (F v) V ∧ A*f v = ∫ u, F v u ∂V := smoothedAbs_fourier_aux hμ ha σ v
  have hd := smoothedAbs_fourier_spatial hμ ha hσ x
  have hf : DifferentiableAt ℝ f x := (stableSmooth_space_derivative hμ ha (show LipschitzWith 1 (abs : ℝ → ℝ) from lipschitzWith_one_norm) hσ x).differentiableAt
  have hder : A * deriv f x = ∫ u, D u ∂V := (hf.hasDerivAt.const_mul A).unique hd.2
  have hprod : Integrable (Function.uncurry J) (V.prod (levyMeasure α)) := by
    have h := (integrable_stableFourierWave_jump hμ ha ha2 hσ x).re.neg
    apply h.congr
    apply ae_of_all
    rintro ⟨u,z⟩
    dsimp only [Function.uncurry,J,W,Pi.neg_apply,RCLike.re_eq_complex_re]
    rw [Complex.div_ofReal_re,neg_div]
  have hJ (z : ℝ) : A*(f (x+z)-f x-z*deriv f x) = ∫ u, J u z ∂V := by
    rw [mul_sub,mul_sub,show A*(z*deriv f x)=z*(A*deriv f x) by ring,hder,(hass (x+z)).2,(hass x).2,
      ← integral_const_mul,← integral_sub (hass (x+z)).1 (hass x).1]
    have h1 : Integrable (fun u => F (x+z) u - F x u) V := (hass (x+z)).1.sub (hass x).1
    have h2 : Integrable (fun u => z*D u) V := hd.1.const_mul z
    rw [← integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    have add : W (x+z) u = W x u * Complex.exp (((u*z:ℝ):ℂ)*Complex.I) := by
      dsimp [W]
      rw [stableFourierWave_eq hμ hσ,stableFourierWave_eq hμ hσ,mul_add,
        Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    change (1-(W (x+z) u).re)/u^2 - (1-(W x u).re)/u^2 - z*((W x u).im/u) = _
    rw [add]
    dsimp only [J,compensatedWave]
    simp only [mul_sub,Complex.sub_re,mul_one,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,mul_one,add_zero,zero_add]
    field_simp
    ring
  have hchar (u : ℝ) : (∫ z, J u z ∂levyMeasure α) =
      -((((stableNormalization α:ℝ):ℂ)*standardStableExponent α u)*W x u).re/u^2 := by
    let H := fun z => W x u * compensatedWave (u*z)
    have hI : Integrable H (levyMeasure α) := (compensatedWave_integrable ha ha2 u).const_mul _
    change (∫ z, -(H z).re/u^2 ∂levyMeasure α) = _
    rw [integral_div,integral_neg,← RCLike.re_eq_complex_re,integral_re hI]
    dsimp only [H]
    rw [integral_const_mul]
    change -((W x u) * (∫ z : ℝ, Complex.exp (((u*z:ℝ):ℂ)*Complex.I)-1-((u*z:ℝ):ℂ)*Complex.I ∂levyMeasure α)).re / u^2 = _
    rw [integral_stable_jump_char ha ha2,← normalized_standardStableExponent ha ha2,mul_comm (W x u)]
    rfl
  change A*(∫ z, f (x+z)-f x-z*deriv f x ∂levyMeasure α) = _
  rw [← integral_const_mul]
  simp_rw [hJ]
  rw [← integral_integral_swap hprod]
  simp_rw [hchar]
  rw [← integral_neg]
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  exact neg_div ..

namespace SectionFour

/-- The backward equation in Lemma 4.1 for f(x)=|x|, with the actual standard stable law, window clock, normalization
and compensated Lévy generator at every interior time and every spatial point. -/
theorem smoothedAbs_backward_generator {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {α R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) (x : ℝ) :
    HasDerivAt (fun v => smoothedAbs μ (windowClockScale d α (stableNormalization α) R t v) x)
      (-windowClockDensity d α R t s *
        oneSidedGenerator α (smoothedAbs μ (windowClockScale d α (stableNormalization α) R t s)) x) s := by
  let σ := windowClockScale d α (stableNormalization α) R t
  let g := windowClockDensity d α R t
  let G := oneSidedGenerator α (smoothedAbs μ (σ s)) x
  let A := absoluteFourierConstant
  have hc := stableNormalization_pos ha ha2
  have ht := smoothedAbs_fourier_time hd hμ ha hc hR hs x
  have hg := smoothedAbs_fourier_generator hμ ha ha2 (windowClockScale_pos hd ha.le hc hR hs.1.le hs.2) x
  have h : HasDerivAt (fun v => A*smoothedAbs μ (σ v) x) (g s*(-(A*G))) s := by
    rw [hg,neg_neg]
    exact ht
  have hA : A ≠ 0 := absoluteFourierConstant_pos.ne'
  convert h.const_mul A⁻¹ using 1
  · funext v
    rw [← mul_assoc,inv_mul_cancel₀ hA,one_mul]
  · field_simp
    ring

end SectionFour
end StablePAM
