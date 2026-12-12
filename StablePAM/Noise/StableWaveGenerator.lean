import StablePAM.Noise.StableCharacteristicWave
import StablePAM.Noise.LevySymbol

/-! The backward jump-generator equation for all real Fourier modes of the standard stable law. -/
open Filter MeasureTheory Set Complex
open scoped Topology
namespace StablePAM

lemma stableFourierWave_spatial_derivative {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α σ : ℝ} (hμ : IsStandardStableLaw α μ) (hσ : 0 < σ) (u x : ℝ) :
    HasDerivAt (stableFourierWave μ σ u) (((u:ℂ)*I)*stableFourierWave μ σ u x) x := by
  have he (v : ℝ) := stableFourierWave_eq hμ hσ u v
  let E := Complex.exp (((σ^α:ℝ):ℂ)*standardStableExponent α u)
  have h := (((((hasDerivAt_id x).const_mul u).ofReal_comp).mul_const I).cexp).mul_const E
  rw [he]
  apply h.congr_of_eventuallyEq (Eventually.of_forall he) |>.congr_deriv
  simp [E]; ring

theorem stableFourierWave_generator {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α σ : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hσ : 0 < σ)
    (L : ℂ →L[ℝ] ℝ) (u x : ℝ) :
    oneSidedGenerator α (fun v => L (stableFourierWave μ σ u v)) x =
      L (((stableNormalization α:ℝ):ℂ)*standardStableExponent α u*stableFourierWave μ σ u x) := by
  let W := stableFourierWave μ σ u
  let J := fun z : ℝ => Complex.exp (((u*z:ℝ):ℂ)*I)-1-((u*z:ℝ):ℂ)*I
  let D := ((u:ℂ)*I)*W x
  have hi : Integrable J (levyMeasure α) := integrable_stable_jump_char ha ha2 u
  have hsp : HasDerivAt W D x := stableFourierWave_spatial_derivative hμ hσ u x
  have hL : HasDerivAt (fun v => L (W v)) (L D) x := L.hasFDerivAt.comp_hasDerivAt x hsp
  have add (z : ℝ) : W (x+z) = W x * Complex.exp (((u*z:ℝ):ℂ)*I) := by
    dsimp [W]
    rw [stableFourierWave_eq hμ hσ,stableFourierWave_eq hμ hσ,mul_add,
      Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  have e (z : ℝ) : L (W (x+z))-L (W x)-z*L D = L (W x*J z) := by
    rw [← smul_eq_mul,← L.map_smul,← L.map_sub,← L.map_sub]
    apply congrArg
    rw [add,Complex.real_smul]
    dsimp [D,J]; push_cast; ring
  change (∫ z, L (W (x+z))-L (W x)-z*deriv (fun v => L (W v)) x ∂levyMeasure α) = _
  rw [hL.deriv]
  simp_rw [e]
  rw [L.integral_comp_comm (hi.const_mul _),integral_const_mul]
  change L (W x * ∫ z : ℝ, Complex.exp (((u*z:ℝ):ℂ)*I)-1-((u*z:ℝ):ℂ)*I ∂levyMeasure α) = _
  rw [integral_stable_jump_char ha ha2,← normalized_standardStableExponent ha ha2]
  exact congrArg L (mul_comm ..)

namespace SectionFour
/-- The backward equation in Lemma 4.1 on both real Fourier modes, at every frequency and every interior time. -/
theorem stableFourierWave_backward_generator {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) (L : ℂ →L[ℝ] ℝ) (u x : ℝ) :
    HasDerivAt (fun v => L (stableFourierWave μ (windowClockScale d α (stableNormalization α) R t v) u x))
      (-(windowClockDensity d α R t s) * oneSidedGenerator α
        (fun v => L (stableFourierWave μ (windowClockScale d α (stableNormalization α) R t s) u v)) x) s := by
  have hc := stableNormalization_pos ha ha2
  have h := L.hasFDerivAt.comp_hasDerivAt s (stableFourierWave_clock_derivative hd hμ ha hc hR hs u x)
  apply h.congr_deriv
  rw [stableFourierWave_generator hμ ha ha2 (windowClockScale_pos hd ha.le hc hR hs.1.le hs.2)]
  rw [mul_assoc (-(_ : ℂ)),← Complex.ofReal_neg,← Complex.real_smul,L.map_smul]
  rfl

end SectionFour
end StablePAM
