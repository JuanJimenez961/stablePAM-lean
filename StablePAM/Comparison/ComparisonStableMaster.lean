import StablePAM.Comparison.ComparisonMaster
import StablePAM.Comparison.ComparisonGeneratorEnvelope
import StablePAM.Comparison.ComparisonSmallError
import StablePAM.Comparison.ComparisonLargeError
import StablePAM.Noise.StableAbsoluteBackward
import StablePAM.Noise.StableBackwardEquation

/-! The terminal comparison for the actual stable smoothing and the normalized stable reference. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
open scoped NNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t p : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

/-- Under the deterministic backward PDE, (4.9) for an arbitrary unit-Lipschitz observable.
The two cutoff integrability conditions follow from the actual stable gradient and cutoff moment
estimates. The reference integral is against the normalized stable law at clock scale σ_R(0). -/
theorem stable_comparison_identity_of_backward_finite_cutoff (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hR : windowClockRadius d α t ≤ R)
    (ht : 0 < t) (hf : LipschitzWith 1 f)
    (hback : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u => windowStableTest d α R t μ f u x)
      (-windowClockDensity d α R t s * windowStableGenerator d α R t μ f s x) s) :
    let v := windowStableTest d α R t μ f
    let h := windowStableGenerator d α R t μ f
    (∫ ω, f (compensatedM α β a b R t t (N ω)) ∂P) -
        (∫ y, f (windowClockScale d α (stableNormalization α) R t 0 * y) ∂μ) =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v := by
  let v := windowStableTest d α R t μ f
  let h := windowStableGenerator d α R t μ f
  let K₁ := windowGradientConstant d α μ
  let K₂ := windowGeneratorConstant d α μ
  let K := max K₁ K₂
  have hα2 := hp.trans hp2
  have hα0 := zero_lt_one.trans hα
  have hR' : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have h₁ : 0 ≤ K₁ := windowGradientConstant_nonneg d μ hα hα2
  have h₂ : 0 ≤ K₂ := windowGeneratorConstant_nonneg d μ hα hα2
  have hK : 0 ≤ K := h₁.trans (le_max_left ..)
  have hv : Continuous (uncurry v) := continuous_windowStableTest hd hμ hα hα2 hR' hf
  have hgrad (s : ℝ) (hs : s ∈ Ico 0 t) :
      LipschitzWith (K*(t-s)^(-1/α)).toNNReal (deriv (v s)) :=
    (windowStableTest_gradient hd hμ hα hα2 hR hf hs).weaken (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)))
  have hlip (s : ℝ) : LipschitzWith 1 (v s) := stableSmooth_lipschitz hμ hα hf _
  have diff (s : ℝ) (hs : s ∈ Ioo 0 t) : Differentiable ℝ (v s) := fun x =>
    (stableSmooth_space_derivative hμ hα hf (windowClockScale_pos hd hα.le (stableNormalization_pos hα hα2) hR hs.1.le hs.2) x).differentiableAt
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) (x : ℝ) : |h s x| ≤ K*(t-s)^(-(α-1)/α) :=
    (windowStableGenerator_bound hd hμ hα hα2 hR hf hs x).trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
  have hc (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (h s) :=
    continuous_oneSidedGenerator hα hα2 (hlip s) (diff s hs) (hgrad s ⟨hs.1.le,hs.2⟩)
  let W := stableWindowItoFamily hd hμ hα hα2 hR ht hf hK hgrad hg hc hback
  have hmeas : Measurable (uncurry h) := measurable_generator_of_continuous hv
  have hmeas' := measurable_deriv_with_param hv
  obtain ⟨_,_,hs⟩ := comparisonMarkError_small hα hp hp2 hpd ht hK (zero_lt_one.trans_le hb) hR'
  have hs' := (hs hβ.le hβ1 ha (ha1.trans hb) P N hN v hv.measurable hmeas' (fun s _ => hlip s)
    diff (fun s hs => hgrad s ⟨hs.1.le,hs.2⟩)).1
  have hb' := (comparisonMarkError_large hN hα hβ.le ha (ha1.trans hb) hR' ht hv.measurable hmeas' (fun s _ => hlip s)).1
  have hmark (s : ℝ) (hs : s ∈ Ioo 0 t) (x c : ℝ) (hc : 0 ≤ c) :=
    integrable_jumpRemainder hα hα2 hc (hlip s) (diff s hs) (hgrad s ⟨hs.1.le,hs.2⟩) x
  have he : -1 < -(α-1)/α := by rw [lt_div_iff₀ hα0]; linarith
  have H := compensatedM_comparison_identity_of_bounds_finite_cutoff hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hR' ht W hmeas hg
    ((integrableOn_time_rpow ht he).const_mul K) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hmark hs' hb'
  have ref : W.v 0 0 = ∫ y, f (windowClockScale d α (stableNormalization α) R t 0 * y) ∂μ := by
    change (∫ y, f (0 + windowClockScale d α (stableNormalization α) R t 0 * y) ∂μ) = _
    simp
  rw [ref] at H
  exact H

/-- Unit-budget specialization. -/
theorem stable_comparison_identity_of_backward (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : windowClockRadius d α t ≤ R)
    (ht : 0 < t) (hf : LipschitzWith 1 f)
    (hback : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u => windowStableTest d α R t μ f u x)
      (-windowClockDensity d α R t s * windowStableGenerator d α R t μ f s x) s) :
    let v := windowStableTest d α R t μ f
    let h := windowStableGenerator d α R t μ f
    (∫ ω, f (compensatedM α β a b R t t (N ω)) ∂P) -
        (∫ y, f (windowClockScale d α (stableNormalization α) R t 0 * y) ∂μ) =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v :=
  stable_comparison_identity_of_backward_finite_cutoff hN hd hμ hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht hf hback

/-- Manuscript (4.9) for every unit-Lipschitz observable, using the actual heat clock
and the standard stable law. The backward equation and all integrability conditions are
discharged for this test. -/
theorem stable_comparison_identity_finite_cutoff (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hR : windowClockRadius d α t ≤ R)
    (ht : 0 < t) (hf : LipschitzWith 1 f) :
    let v := windowStableTest d α R t μ f
    let h := windowStableGenerator d α R t μ f
    (∫ ω, f (compensatedM α β a b R t t (N ω)) ∂P) -
        (∫ y, f (windowClockScale d α (stableNormalization α) R t 0 * y) ∂μ) =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v :=
  stable_comparison_identity_of_backward_finite_cutoff hN hd hμ hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht hf
    (fun _ hs x => stableSmooth_backward_generator hd hμ hα (hp.trans hp2) hR hs hf x)

/-- Unit-budget specialization. -/
theorem stable_comparison_identity (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : windowClockRadius d α t ≤ R)
    (ht : 0 < t) (hf : LipschitzWith 1 f) :
    let v := windowStableTest d α R t μ f
    let h := windowStableGenerator d α R t μ f
    (∫ ω, f (compensatedM α β a b R t t (N ω)) ∂P) -
        (∫ y, f (windowClockScale d α (stableNormalization α) R t 0 * y) ∂μ) =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v :=
  stable_comparison_identity_finite_cutoff hN hd hμ hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht hf

/-- The full terminal comparison for the nonsmooth observable |x|, with its backward PDE
proved for the actual standard stable law and the heat-window clock. -/
theorem stable_comparison_identity_abs_finite_cutoff (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hR : windowClockRadius d α t ≤ R) (ht : 0 < t) :
    let v := windowStableTest d α R t μ abs
    let h := windowStableGenerator d α R t μ abs
    (∫ ω, |compensatedM α β a b R t t (N ω)| ∂P) -
        (∫ y, |windowClockScale d α (stableNormalization α) R t 0 * y| ∂μ) =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v :=
  stable_comparison_identity_of_backward_finite_cutoff hN hd hμ hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht
    (by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
    (fun _ hs x => smoothedAbs_backward_generator hd hμ hα (hp.trans hp2) hR hs x)

/-- Unit-budget specialization. -/
theorem stable_comparison_identity_abs (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : windowClockRadius d α t ≤ R) (ht : 0 < t) :
    let v := windowStableTest d α R t μ abs
    let h := windowStableGenerator d α R t μ abs
    (∫ ω, |compensatedM α β a b R t t (N ω)| ∂P) -
        (∫ y, |windowClockScale d α (stableNormalization α) R t 0 * y| ∂μ) =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v :=
  stable_comparison_identity_abs_finite_cutoff hN hd hμ hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht

end StablePAM.SectionFour
