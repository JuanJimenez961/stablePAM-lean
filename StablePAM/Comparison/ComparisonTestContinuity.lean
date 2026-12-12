import StablePAM.Comparison.ComparisonItoTest
import StablePAM.Comparison.WindowClockDerivative
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Joint continuity of the heat-window stable average and its spatial derivative. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {α c R t : ℝ}

/-- The full time function used in the stable average is continuous, including at zero
and at the terminal time where its scale vanishes. -/
theorem windowClockScale_continuous (hd : 1 ≤ d) (hα : 1 ≤ α) (hc : 0 < c)
    (hR : 0 < R) : Continuous (windowClockScale d α c R t) := by
  let g := windowClockDensity d α R t
  have hm : Measurable g := windowClockDensity_measurable ..
  have bound (s : ℝ) : ‖g s‖ ≤ (2:ℝ)^d := by
    by_cases hs : s ∈ Ioo 0 t
    · have h := windowClockDensity_bounds hd hα hR hs
      have hnn : 0 ≤ g s := by dsimp [g,windowClockDensity]; split_ifs <;> positivity
      exact (Real.norm_of_nonneg hnn).le.trans h.2
    · simp only [g,windowClockDensity,ite_eq_right hs,norm_zero]
      positivity
  have hi (l r : ℝ) : IntervalIntegrable g volume l r := by
    apply (intervalIntegrable_const (c := (2:ℝ)^d)).mono_fun hm.aestronglyMeasurable
    exact ae_of_all _ fun s => (bound s).trans (le_abs_self _)
  have he (s : ℝ) : (∫ r in Ioo s t, g r) = -(∫ r in t..s, g r) := by
    rw [← intervalIntegral.integral_symm]
    rcases le_total s t with h|h
    · rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]
    · rw [Ioo_eq_empty_of_le h,setIntegral_empty,intervalIntegral.integral_symm,intervalIntegral.integral_of_le h]
      apply (neg_eq_zero.mpr ?_).symm
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hh : r ∉ Ioo 0 t := fun H => (not_lt.mpr hr.1.le) H.2
      simp [g,windowClockDensity,hh]
  have hcont := (intervalIntegral.continuous_primitive hi t).neg
  have H : Continuous (fun s => c * -(∫ r in t..s, g r)) := continuous_const.mul hcont
  have HH := H.rpow_const (p := 1/α) (fun _ => Or.inr (one_div_nonneg.mpr (zero_le_one.trans hα)))
  change Continuous (fun s => (c * ∫ r in Ioo s t, g r) ^ (1/α))
  simpa only [← he] using HH

/-- Stable averaging of a Lipschitz function is jointly continuous in scale and position,
without any smoothness of the input function. -/
theorem continuous_stableSmooth {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsStandardStableLaw α μ)
    (ha : 1 < α) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) : Continuous (uncurry (stableSmooth μ f)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let B := fun y : ℝ => ‖f 0‖ + (‖q.2‖+1) + (‖q.1‖+1)*‖y‖
  have hi : Integrable B μ := (integrable_const _).add ((integrable_id_of_standardStableLaw hμ ha).norm.const_mul _)
  have hx : ∀ᶠ v : ℝ × ℝ in 𝓝 q, ‖v.2‖ < ‖q.2‖+1 := (continuous_snd.norm.continuousAt.tendsto.eventually
    (Iio_mem_nhds (lt_add_one ‖q.2‖)))
  have hs : ∀ᶠ v : ℝ × ℝ in 𝓝 q, ‖v.1‖ < ‖q.1‖+1 := (continuous_fst.norm.continuousAt.tendsto.eventually
    (Iio_mem_nhds (lt_add_one ‖q.1‖)))
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact Eventually.of_forall fun v => (stableSmooth_integrable hμ ha hf v.1 v.2).aestronglyMeasurable
  · filter_upwards [hx,hs] with v hv hr
    apply ae_of_all
    intro y
    have he : ‖f (v.2+v.1*y)-f 0‖ ≤ ‖v.2+v.1*y‖ := by simpa [dist_eq_norm] using hf.dist_le_mul (v.2+v.1*y) 0
    have h1 := norm_add_le (f (v.2+v.1*y)-f 0) (f 0)
    have h2 := norm_add_le v.2 (v.1*y)
    rw [sub_add_cancel] at h1
    rw [norm_mul] at h2
    dsimp only [B]
    linarith [mul_le_mul_of_nonneg_right hr.le (norm_nonneg y)]
  · exact hi
  · exact ae_of_all _ fun y => (hf.continuous.comp (continuous_snd.add (continuous_fst.mul continuous_const))).continuousAt.tendsto

/-- Spatially equi-Lipschitz derivatives are jointly continuous on any time strip on
which the functions themselves are jointly continuous. -/
theorem continuousOn_spatial_deriv {v : ℝ → ℝ → ℝ} {S : Set ℝ} (hv : Continuous (uncurry v))
    (hdiff : ∀ s ∈ S, Differentiable ℝ (v s)) {K : ℝ≥0}
    (hlip : ∀ s ∈ S, LipschitzWith K (deriv (v s))) :
    ContinuousOn (fun q : ℝ × ℝ => deriv (v q.1) q.2) (S ×ˢ univ) := by
  let δ := fun n : ℕ => (1 : ℝ)/(n+1)
  let F := fun n (q : ℝ × ℝ) => (v q.1 (q.2 + δ n)-v q.1 q.2)/δ n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hF (n : ℕ) : Continuous (F n) := ((hv.comp
    (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hv).div_const _
  have hE (n : ℕ) (q : ℝ × ℝ) (hq : q ∈ S ×ˢ univ) :
      dist (deriv (v q.1) q.2) (F n q) ≤ K*δ n := by
    have hp : q.2 < q.2+δ n := lt_add_of_pos_right _ (hδ n)
    obtain ⟨c,hc,h⟩ := exists_deriv_eq_slope (v q.1) hp (hdiff _ hq.1).continuous.continuousOn
      (hdiff _ hq.1).differentiableOn
    rw [add_sub_cancel_left] at h
    change dist _ ((v q.1 (q.2+δ n)-v q.1 q.2)/δ n) ≤ _
    rw [← h]
    apply ((hlip _ hq.1).dist_le_mul q.2 c).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hc.1.le)]
    linarith [hc.2]
  have hu : TendstoUniformlyOn F (fun q : ℝ × ℝ => deriv (v q.1) q.2) atTop (S ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hlim : Tendsto (fun n => (K:ℝ)*δ n) atTop (𝓝 0) := by
      simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (K:ℝ)
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
    exact fun q hq => (hE n q hq).trans_lt hn
  exact hu.continuousOn (Frequently.of_forall fun n => (hF n).continuousOn)

end StablePAM.SectionFour
