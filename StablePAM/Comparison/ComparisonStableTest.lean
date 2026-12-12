import StablePAM.Comparison.ComparisonTestContinuity
import StablePAM.Comparison.ComparisonItoTerminal
import StablePAM.Comparison.ComparisonTime
import StablePAM.Noise.StableNormalization

/-! Compact-strip and terminal test data for the actual normalized stable window average. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
namespace StablePAM.SectionFour

noncomputable def windowStableTest (d : ℕ) (α R t : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  stableSmooth μ f (windowClockScale d α (stableNormalization α) R t s)

noncomputable def windowStableGenerator (d : ℕ) (α R t : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  oneSidedGenerator α (windowStableTest d α R t μ f s)

theorem measurable_generator_of_continuous {α : ℝ} {v : ℝ → ℝ → ℝ} (hv : Continuous (uncurry v)) :
    Measurable (uncurry fun s => oneSidedGenerator α (v s)) := by
  have hd := measurable_deriv_with_param hv
  let F := fun w : (ℝ × ℝ) × ℝ => v w.1.1 (w.1.2+w.2) - v w.1.1 w.1.2 - w.2 * deriv (v w.1.1) w.1.2
  have hm : Measurable F := ((hv.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add measurable_snd))).sub (hv.measurable.comp measurable_fst)).sub
    (measurable_snd.mul (hd.comp measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := levyMeasure α)).measurable

variable {d : ℕ} {α R t : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

theorem continuous_windowStableTest (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    (hR : 0 < R) (hf : LipschitzWith 1 f) : Continuous (uncurry (windowStableTest d α R t μ f)) :=
  (continuous_stableSmooth hμ ha hf).comp
    (((windowClockScale_continuous (t := t) hd ha.le (stableNormalization_pos ha ha2) hR).comp
      continuous_fst).prodMk continuous_snd)

theorem windowStableTest_gradient_strip {K : ℝ} (hK : 0 ≤ K) {T : ℝ} (hTt : T < t)
    (hgrad : ∀ s ∈ Ico 0 t, LipschitzWith (K*(t-s)^(-1/α)).toNNReal (deriv (windowStableTest d α R t μ f s)))
    (ha : 0 < α) : ∀ s ∈ Icc 0 T, LipschitzWith (K*(t-T)^(-1/α)).toNNReal (deriv (windowStableTest d α R t μ f s)) := by
  intro s hs
  apply (hgrad s ⟨hs.1,hs.2.trans_lt hTt⟩).weaken
  apply Real.toNNReal_mono
  apply mul_le_mul_of_nonneg_left _ hK
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hTt) (by linarith [hs.2]) (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)

set_option maxHeartbeats 700000 in
/-- Construct all temporal and probabilistic test data from the three deterministic smoothing
estimates. The time primitive is proved by calculus on each strip, including its initial boundary. -/
noncomputable def stableWindowItoFamily (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ)
    (ha : 1 < α) (ha2 : α < 2) (hR : windowClockRadius d α t ≤ R) (ht : 0 < t)
    (hf : LipschitzWith 1 f) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ s ∈ Ico 0 t, LipschitzWith (K*(t-s)^(-1/α)).toNNReal (deriv (windowStableTest d α R t μ f s)))
    (hgen : ∀ s ∈ Ioo 0 t, ∀ x, |windowStableGenerator d α R t μ f s x| ≤ K*(t-s)^(-(α-1)/α))
    (hcont : ∀ s ∈ Ioo 0 t, Continuous (windowStableGenerator d α R t μ f s))
    (hback : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u => windowStableTest d α R t μ f u x)
      (-windowClockDensity d α R t s * windowStableGenerator d α R t μ f s x) s) :
    WindowItoFamily t := by
  let v := windowStableTest d α R t μ f
  let g := windowClockDensity d α R t
  let σ := windowClockScale d α (stableNormalization α) R t
  let H := windowStableGenerator d α R t μ f
  let vs := fun s x => -g s * H s x
  let e := -(α-1)/α
  let G := fun s => ((2:ℝ)^d*K)*(t-s)^e
  have hα := zero_lt_one.trans ha
  have hR' : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have hc := stableNormalization_pos ha ha2
  have hcv : Continuous (uncurry v) := continuous_windowStableTest hd hμ ha ha2 hR' hf
  have hmH : Measurable (uncurry H) := measurable_generator_of_continuous hcv
  have hmvs : Measurable (uncurry vs) := ((windowClockDensity_measurable ..).comp measurable_fst).neg.mul hmH
  have hx (s : ℝ) (hs : s ∈ Ico 0 t) (x : ℝ) : DifferentiableAt ℝ (v s) x :=
    (stableSmooth_space_derivative hμ ha hf (windowClockScale_pos hd ha.le hc hR hs.1 hs.2) x).differentiableAt
  have hlip (s : ℝ) : LipschitzWith 1 (v s) := stableSmooth_lipschitz hμ ha hf _
  have hnn : 0 ≤ (2:ℝ)^d * K := mul_nonneg (by positivity) hK
  have hG (s : ℝ) (hs : s ∈ Ioo 0 t) (x : ℝ) : ‖vs s x‖ ≤ G s := by
    have hnon : 0 ≤ g s := by dsimp [g,windowClockDensity]; split_ifs <;> positivity
    rw [show vs s x = -g s * H s x from rfl,norm_mul,norm_neg,Real.norm_of_nonneg hnon]
    calc
      _ ≤ (2:ℝ)^d * (K * (t-s)^e) := mul_le_mul (windowClockDensity_bounds hd ha.le hR' hs).2
        (hgen s hs x) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [G]; ring
  have he : -1 < e := by dsimp [e]; rw [lt_div_iff₀ hα]; linarith
  refine ⟨v,(fun s => deriv (v s)),vs,f,hcv.measurable,measurable_deriv_with_param hcv,hmvs,?_,hf,
    (fun s _ => hlip s),?_,⟨G,(integrableOn_time_rpow ht he).const_mul _,hG⟩⟩
  · intro T hT
    let B := max 1 (((2:ℝ)^d*K)*(t-T)^e)
    have hB : 0 ≤ B := zero_le_one.trans (le_max_left ..)
    have htB (s : ℝ) (hs : s ∈ Ioc 0 T) (x : ℝ) : ‖vs s x‖ ≤ B := by
      apply (hG s ⟨hs.1,hs.2.trans_lt hT.2⟩ x).trans
      apply le_trans _ (le_max_right ..)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hT.2) (by linarith [hs.2]) (div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le)) hnn
    refine ⟨⟨v,(fun s => deriv (v s)),vs,hcv.measurable,measurable_deriv_with_param hcv,hmvs,
      continuousOn_spatial_deriv hcv (fun s hs x => hx s ⟨hs.1,hs.2.trans_lt hT.2⟩ x)
        (windowStableTest_gradient_strip hK hT.2 hgrad hα),
      (fun s hs => continuous_const.mul (hcont s ⟨hs.1,hs.2.trans_lt hT.2⟩)),
      (fun s hs x => (hx s ⟨hs.1,hs.2.trans_lt hT.2⟩ x).hasDerivAt),?_,B,hB,
      (fun s _ x => (norm_deriv_le_of_lipschitz (x₀ := x) (hlip s)).trans (le_max_left ..)),htB⟩,rfl,rfl,rfl⟩
    intro l hl r hr hlr x
    rw [← intervalIntegral.integral_of_le hlr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr (hcv.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro s hs
      exact hback s ⟨hl.1.trans_lt hs.1,hs.2.trans (hr.2.trans_lt hT.2)⟩ x
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
      apply (integrableOn_const (C := B) (by simp)).mono' ((hmvs.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))] with s hs
      exact htB s ⟨hl.1.trans_lt hs.1,hs.2.trans hr.2⟩ x
  · have hσ : Continuous σ := windowClockScale_continuous hd ha.le hc hR'
    have hzero : σ t = 0 := by simp [σ,windowClockScale,Real.zero_rpow (inv_ne_zero hα.ne')]
    refine ⟨fun s => |σ s| * (∫ y, |y| ∂μ),?_,fun s _ x => stableSmooth_sub_le hμ ha hf _ _⟩
    simpa only [hzero,abs_zero,zero_mul] using
      (hσ.abs.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds |>.mul_const (∫ y, |y| ∂μ)

end StablePAM.SectionFour
