import StablePAM.Comparison.WindowClockDerivative
import StablePAM.Noise.StableNormalization

/-! Exact Fourier modes of the stable smoothing at the actual heat-window clock. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace StablePAM

noncomputable def standardStableExponent (α u : ℝ) : ℂ :=
  -((|u|^α : ℝ) : ℂ) + ((|u|^α * Real.sign u * Real.tan (Real.pi*α/2) : ℝ) : ℂ)*Complex.I

/-- The manuscript normalization converts the standard-law exponent to the compensated jump symbol. -/
theorem normalized_standardStableExponent {α : ℝ} (ha : 1 < α) (ha2 : α < 2) (u : ℝ) :
    (stableNormalization α : ℂ) * standardStableExponent α u =
    ((Real.Gamma (2-α)/(α-1):ℝ):ℂ) * (-((u:ℂ)*Complex.I))^(α:ℂ) := by
  let θ := Real.pi*α/2
  have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by dsimp [θ]; nlinarith [Real.pi_pos]) (by dsimp [θ]; nlinarith [Real.pi_pos])
  let z : ℂ := -((u:ℂ)*Complex.I)
  have hn : ‖z‖ = |u| := by simp [z]
  have hv : z^(α:ℂ) = (((-Real.cos θ : ℝ):ℂ) * standardStableExponent α u) := by
    apply Complex.ext
    · rw [Complex.cpow_ofReal_re,hn]
      simp only [standardStableExponent,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
        Complex.I_re]
      rcases lt_trichotomy u 0 with hu|rfl|hu
      · have e : z = (((-u:ℝ):ℂ)*Complex.I) := by simp [z]
        rw [e,Complex.arg_real_mul _ (neg_pos.mpr hu),Complex.arg_I]
        dsimp [θ]; ring_nf
      · simp [Real.zero_rpow (zero_lt_one.trans ha).ne']
      · have e : z = ((u:ℂ)*(-Complex.I)) := by simp [z]
        rw [e,Complex.arg_real_mul _ hu,Complex.arg_neg_I,neg_mul,Real.cos_neg]
        dsimp [θ]; ring_nf
    · rw [Complex.cpow_ofReal_im,hn]
      simp only [standardStableExponent,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.add_im,Complex.neg_im,Complex.ofReal_im,
        Complex.I_im,mul_one,Complex.ofReal_re,neg_zero,zero_add,Real.tan_eq_sin_div_cos]
      change |u|^α * Real.sin (z.arg*α) = -Real.cos θ * (|u|^α * Real.sign u * (Real.sin θ / Real.cos θ))
      rcases lt_trichotomy u 0 with hu|rfl|hu
      · have e : z = (((-u:ℝ):ℂ)*Complex.I) := by simp [z]
        rw [e,Complex.arg_real_mul _ (neg_pos.mpr hu),Complex.arg_I,Real.sign_of_neg hu,
          show Real.pi/2*α = θ by dsimp [θ]; ring]
        field_simp [hc.ne] <;> ring
      · simp [Real.zero_rpow (zero_lt_one.trans ha).ne']
      · have e : z = ((u:ℂ)*(-Complex.I)) := by simp [z]
        rw [e,Complex.arg_real_mul _ hu,Complex.arg_neg_I,neg_mul,Real.sin_neg,Real.sign_of_pos hu,
          show Real.pi/2*α = θ by dsimp [θ]; ring]
        field_simp [hc.ne] <;> ring
  change _ = _ * z^(α:ℂ)
  rw [hv,← mul_assoc,stableNormalization,abs_of_neg hc,Complex.ofReal_mul]

/-- Complex Fourier wave averaged under the actual law, with unnormalized Euclidean frequency. -/
noncomputable def stableFourierWave (μ : Measure ℝ) (σ u x : ℝ) : ℂ :=
  ∫ y, Complex.exp (((u*(x+σ*y):ℝ):ℂ)*Complex.I) ∂μ

theorem stableFourierWave_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
    {σ : ℝ} (hσ : 0 < σ) (u x : ℝ) :
    stableFourierWave μ σ u x = Complex.exp (((u*x:ℝ):ℂ)*Complex.I) *
      Complex.exp (((σ^α:ℝ):ℂ)*standardStableExponent α u) := by
  have e : stableFourierWave μ σ u x = Complex.exp (((u*x:ℝ):ℂ)*Complex.I) * charFun μ (σ*u) := by
    rw [stableFourierWave,charFun_apply_real,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e,hμ]
  apply congrArg
  apply congrArg
  have hs : Real.sign (σ*u) = Real.sign u := by
    rcases lt_trichotomy u 0 with h|rfl|h
    · rw [Real.sign_of_neg h,Real.sign_of_neg (mul_neg_of_pos_of_neg hσ h)]
    · simp
    · rw [Real.sign_of_pos h,Real.sign_of_pos (mul_pos hσ h)]
  rw [abs_mul,abs_of_pos hσ,Real.mul_rpow hσ.le (abs_nonneg u),hs]
  unfold standardStableExponent
  push_cast; ring

namespace SectionFour
/-- The Fourier mode of the smoothed observable solves the clock ODE with the exact multiplier. -/
theorem stableFourierWave_clock_derivative {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {α c R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) (u x : ℝ) :
    HasDerivAt (fun v => stableFourierWave μ (windowClockScale d α c R t v) u x)
      ((-((windowClockDensity d α R t s:ℝ):ℂ)) *
       ((c:ℂ)*standardStableExponent α u) * stableFourierWave μ (windowClockScale d α c R t s) u x) s := by
  let σ := windowClockScale d α c R t
  let g := windowClockDensity d α R t
  let E := standardStableExponent α u
  let Q := Complex.exp (((u*x:ℝ):ℂ)*Complex.I)
  have hσ := windowClockScale_pos hd ha.le hc hR hs.1.le hs.2
  have hsc := windowClockScale_hasDerivAt hd ha.le hc hR hs
  have H := (hsc.rpow_const (p := α) (Or.inl hσ.ne')).ofReal_comp
  have hD := ((H.mul_const E).cexp).const_mul Q
  have hval : ((-(c/α) * g s * (σ s)^(1-α)) * α * (σ s)^(α-1)) = -g s*c := by
    have e := Real.rpow_add hσ (1-α) (α-1)
    rw [show 1-α+(α-1)=0 by ring,Real.rpow_zero] at e
    calc
      _ = -(c/α)*α*g s * ((σ s)^(1-α)*(σ s)^(α-1)) := by ring
      _ = _ := by rw [← e, mul_one]; field_simp
  rw [show stableFourierWave μ (σ s) u x = Q * Complex.exp (((σ s^α:ℝ):ℂ)*E) from stableFourierWave_eq hμ hσ u x]
  have hD' := hD.congr_of_eventuallyEq (f₁ := fun v => stableFourierWave μ (σ v) u x) (by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
    exact stableFourierWave_eq hμ (windowClockScale_pos hd ha.le hc hR hv.1.le hv.2) u x)
  convert hD' using 1
  change -(g s:ℂ) * ((c:ℂ)*E) * (Q*_) = Q*(_*((( _ : ℝ):ℂ)*E))
  rw [hval]; push_cast; ring

end SectionFour
end StablePAM
