import StablePAM.Comparison.ComparisonGeneratorEnvelope
import StablePAM.Comparison.ComparisonGeneratorLipschitz
import StablePAM.Comparison.WindowClockDerivative
import StablePAM.Noise.StableBackwardEquation
import StablePAM.Noise.StableSpatialRegularity
import StablePAM.Noise.StandardStableLaw

/-! The backward equation and uniform estimates of manuscript Lemma 4.1. -/

open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace StablePAM.SectionFour

/-- The spatial supremum of the absolute time derivative is measurable for interior times. -/
theorem windowStableTest_timeSup_measurable
    {d : ℕ} (hd : 1 ≤ d) {α R t : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    (hR : windowClockRadius d α t ≤ R) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    Measurable (fun s : Ioo 0 t => ⨆ x : ℝ, ENNReal.ofReal
      |deriv (fun u => windowStableTest d α R t μ f u x) s.1|) := by
  let D (x : ℝ) (s : Ioo 0 t) := ENNReal.ofReal
    |deriv (fun u => windowStableTest d α R t μ f u x) s.1|
  have hD (s : Ioo 0 t) (x : ℝ) : D x s =
      ENNReal.ofReal |-(windowClockDensity d α R t s) * windowStableGenerator d α R t μ f s x| := by
    unfold D windowStableGenerator windowStableTest
    rw [(stableSmooth_backward_generator hd hμ ha ha2 hR s.2 hf x).deriv]
  have hmeas : Measurable (⨆ x : ℝ, D x) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro x
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((measurable_deriv fun u => windowStableTest d α R t μ f u x).comp measurable_subtype_coe))
    · intro s
      have hcont := (windowStableGenerator_lipschitz hd hμ ha ha2 hR hf s.2).continuous
      have H : Continuous (fun x => D x s) := by
        simp_rw [hD]
        exact ENNReal.continuous_ofReal.comp
          ((continuous_const.mul hcont).abs)
      exact H.lowerSemicontinuous
  change Measurable (fun s => ⨆ x : ℝ, D x s)
  have heq : (fun s => ⨆ x : ℝ, D x s) = ⨆ x : ℝ, D x := by
    funext s
    rw [iSup_apply]
  rwa [heq]

/-- Convert the nonnegative integral estimate to the ordinary integral of the real supremum. -/
private theorem integrableOn_time_supremum_of_lintegral_le
    {t M σ : ℝ} {D : ℝ → ℝ → ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hm : Measurable (fun s : Ioo 0 t => ⨆ x : ℝ, ENNReal.ofReal |D s.1 x|))
    (h : (∫⁻ s in Ioo 0 t, ⨆ x : ℝ, ENNReal.ofReal |D s x|) ≤
      ENNReal.ofReal M * ENNReal.ofReal σ) :
    IntegrableOn (fun s => ⨆ x : ℝ, |D s x|) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, ⨆ x : ℝ, |D s x|) ≤ M * σ := by
  let F (s : ℝ) : ℝ≥0∞ := ⨆ x : ℝ, ENNReal.ofReal |D s x|
  have hmeas : AEMeasurable F (volume.restrict (Ioo 0 t)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hm
  have hbound : (∫⁻ s in Ioo 0 t, F s) ≤ ENNReal.ofReal (M * σ) := by
    simpa only [ENNReal.ofReal_mul hM] using h
  have hfin := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have eqSup (s : ℝ) : (F s).toReal = ⨆ x : ℝ, |D s x| := by
    unfold F
    rw [ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  simp_rw [← eqSup]
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin, ?_⟩
  rw [integral_toReal hmeas (ae_lt_top' hmeas hfin)]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hM hσ)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- Lemma 4.1 for the unit-scale, totally right-skewed stable law. The same constant works
for every test function, radius and time in the stated ranges. The spatial estimates
include time zero; the time derivative in the backward equation is taken at interior times. -/
theorem windowStableTest_smoothing {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    let μ : Measure ℝ := standardStableLaw α ha ha2
    ∃ C : ℝ, 0 < C ∧ ∀ {t R : ℝ}, 0 < t → windowClockRadius d α t ≤ R →
      ∀ {f : ℝ → ℝ}, LipschitzWith 1 f →
      let Ψ := windowStableTest d α R t μ f
      let σ := windowClockScale d α (stableNormalization α) R t
      let g := windowClockDensity d α R t
      (∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u => Ψ u x)
        (-(g s) * oneSidedGenerator α (Ψ s) x) s) ∧
      (∀ s ∈ Ico 0 t, ContDiff ℝ ∞ (Ψ s) ∧ ∀ x, |deriv (Ψ s) x| ≤ 1 ∧
        |deriv (deriv (Ψ s)) x| ≤ C * (t-s)^(-1/α)) ∧
      (∀ s ∈ Ico 0 t,
        (∀ x, |oneSidedGenerator α (Ψ s) x| ≤ C * (t-s)^(-(α-1)/α)) ∧
        LipschitzWith (C * (t-s)^(-1:ℝ)).toNNReal (oneSidedGenerator α (Ψ s))) ∧
      (let H := fun s => ⨆ x : ℝ, |deriv (fun u => Ψ u x) s|
       IntegrableOn H (Ioo 0 t) ∧ (∫ s in Ioo 0 t, H s) ≤ (∫ y, |y| ∂μ) * σ 0) ∧
      (∀ s ∈ Ico 0 t, ∀ x, |Ψ s x - f x| ≤ (∫ y, |y| ∂μ) * σ s) := by
  let μ : Measure ℝ := standardStableLaw α ha ha2
  let : IsProbabilityMeasure μ := (standardStableLaw α ha ha2).prop
  have hμ : IsStandardStableLaw α μ := isStandardStableLaw_standardStableLaw ha ha2
  let C := max 1 (max (windowGradientConstant d α μ)
    (max (windowGeneratorConstant d α μ) (windowGeneratorLipConstant d α μ)))
  have hgrad : windowGradientConstant d α μ ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hgen : windowGeneratorConstant d α μ ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlip : windowGeneratorLipConstant d α μ ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t R ht hR f hf
  let σ := windowClockScale d α (stableNormalization α) R t
  have hσ {s : ℝ} (hs : s ∈ Ico 0 t) : 0 < σ s :=
    windowClockScale_pos hd ha.le (stableNormalization_pos ha ha2) hR hs.1 hs.2
  refine ⟨fun s hs x => stableSmooth_backward_generator hd hμ ha ha2 hR hs hf x, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨stableSmooth_contDiff hμ ha hf (hσ hs), ?_⟩
    intro x
    have hpow := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) (-1/α)
    have hK := mul_nonneg (windowGradientConstant_nonneg d μ ha ha2) hpow
    have hbound := norm_deriv_le_of_lipschitz (x₀ := x) (windowStableTest_gradient hd hμ ha ha2 hR hf hs)
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hK] at hbound
    refine ⟨?_, hbound.trans (mul_le_mul_of_nonneg_right hgrad hpow)⟩
    change |deriv (stableSmooth μ f (σ s)) x| ≤ 1
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      norm_deriv_le_of_lipschitz (x₀ := x) (stableSmooth_lipschitz hμ ha hf (σ s))
  · intro s hs
    refine ⟨fun x => (windowStableGenerator_bound_Ico hd hμ ha ha2 hR hf hs x).trans
      (mul_le_mul_of_nonneg_right hgen (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)), ?_⟩
    exact (windowStableGenerator_lipschitz_Ico hd hμ ha ha2 hR hf hs).weaken
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_right hlip (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)))
  · exact integrableOn_time_supremum_of_lintegral_le
      (D := fun s x => deriv (fun u => windowStableTest d α R t μ f u x) s)
      (integral_nonneg abs_nonneg) (hσ ⟨le_rfl, ht⟩).le
      (windowStableTest_timeSup_measurable hd hμ ha ha2 hR hf)
      (stableSmooth_windowClock_time_variation hd hμ ha (stableNormalization_pos ha ha2) hR ht hf)
  · intro s hs x
    simpa only [windowStableTest, abs_of_pos (hσ hs), mul_comm] using stableSmooth_sub_le hμ ha hf (σ s) x

end StablePAM.SectionFour
