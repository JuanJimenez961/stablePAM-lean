import StablePAM.Blocks.BoundedBudgetMoments

/-! Necessity of a vanishing critical parameter in the case of bounded critical budget. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace StablePAM.SectionFour

private theorem absLipschitz : LipschitzWith 1 (abs : ℝ → ℝ) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

theorem integral_abs_le_clipped_add_excess {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x) μ) (K : ℝ) :
    (∫ x, |x| ∂μ) = (∫ x, min |x| K ∂μ) + ∫ x, absoluteExcess K x ∂μ := by
  rw [← integral_add (integrable_lipschitz_one hi (absLipschitz.min_const K)) (integrable_lipschitz_one hi (absoluteExcess_lipschitz K))]
  apply integral_congr_ae; apply ae_of_all; intro x
  change |x| = min |x| K + max (|x|-K) 0
  rcases le_total |x| K with H|H
  · rw [min_eq_left H,max_eq_right (sub_nonpos.mpr H),add_zero]
  · rw [min_eq_right H,max_eq_left (sub_nonneg.mpr H)]; ring

/-- Proposition 5.12. Assuming an eventual finite critical budget, convergence of the full
spatial averages in distribution implies that the critical rate tends to zero. -/
theorem comparisonRate_tendsto_zero_of_bounded_weak
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t A : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hd : 1≤d) (hα : 1<α) (hα2 : α<2)
    (hda : (d:ℝ)*(α-1)/2<1) (ht : 0<t) {β : ℝ → ℝ} (hβ : ∀ᶠ R in atTop, 0<β R)
    (hbound : ∀ᶠ R in atTop, comparisonRate α (β R) R ≤ A)
    (hweak : Tendsto (fun R => fullWindowProbabilityLaw N P α (β R) R t) atTop
      (𝓝 (sharpBoxProbabilityLaw d α t (standardStableLaw α hα hα2)))) :
    Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0) := by
  let q := (1+α)/2
  have hq : 1<q := by dsimp [q]; linarith
  have hqa : q<α := by dsimp [q]; linarith
  let μ := sharpBoxLaw d α t (standardStableLaw α hα hα2)
  let ν := fun R => fullWindowLaw N P α (β R) R t
  have hj : Integrable (fun x : ℝ => x) μ := integrable_sharpBoxLaw_id
    (integrable_id_of_standardStableLaw (isStandardStableLaw_standardStableLaw hα hα2) hα)
  obtain ⟨c,C,R₀,hc,hC,_,H⟩ := bounded_budget_window_moments hd hα hα2 hda ht
    (show 0<max 1 A from zero_lt_one.trans_le (le_max_left _ _)) hq hqa
  have hβ1 := eventually_coupling_le_one hα hβ hbound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < c*ε/3 := by positivity
  have pow0 : Tendsto (fun K : ℝ => K^(1-q)) atTop (𝓝 0) := by
    simpa only [show 1-q= -(q-1) by ring] using tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have K0 : Tendsto (fun K : ℝ => C*K^(1-q)) atTop (𝓝 0) := by simpa using pow0.const_mul C
  obtain ⟨K,hK,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and (K0.eventually (gt_mem_nhds hδ))).exists
  let f : ℝ → ℝ := fun x => min |x| K
  have hf : LipschitzWith 1 f := absLipschitz.min_const K
  have hfbd : ∃ B : ℝ, ∀ x y, dist (f x) (f y) ≤ B := by
    refine ⟨K,fun x y => ?_⟩
    have hpos (x : ℝ) : 0≤f x := le_min (abs_nonneg _) hK.le
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hpos x,hpos y,min_le_right |x| K,min_le_right |y| K,show f x=min |x| K by rfl,show f y=min |y| K by rfl]
  have hw := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hweak) f hfbd ⟨1,hf⟩
  change Tendsto (fun R => ∫ x, f x ∂ν R) atTop (𝓝 (∫ x, f x ∂μ)) at hw
  have hw' := hw.eventually_lt_const (show (∫ x,f x ∂μ)<(∫ x,f x ∂μ)+c*ε/3 by linarith only [hδ])
  have half : Tendsto (fun R : ℝ => R^(-(1:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : 0<(1:ℝ)/2)
  have err : Tendsto (fun R : ℝ => C*(R⁻¹+R^(-(1:ℝ)/2))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.add half).const_mul C
  have hclip := integral_mono (integrable_lipschitz_one hj hf) hj.abs (fun x => min_le_left |x| K)
  filter_upwards [hβ,hβ1,hbound,eventually_ge_atTop R₀,eventually_ge_atTop (1:ℝ),hw',err.eventually (gt_mem_nhds hδ)] with R hβr hβr1 hA hR hr₁ hcvg htail
  have hv := H hβr hβr1 hR (hA.trans (le_max_right _ _)) hN
  have excess := hv.2 K hK
  have hlow := hv.1
  have hi := integrable_fullWindowLaw_id (R := R) hN hα hα2 hda hβr.le ht.le
  have split := integral_abs_le_clipped_add_excess hi K
  change (∫ x,|x| ∂ν R) = (∫ x,f x ∂ν R)+_ at split
  change _ ≤ (∫ x,|x| ∂ν R)-(∫ x,|x| ∂μ) at hlow
  change (∫ x,f x ∂μ) ≤ (∫ x,|x| ∂μ) at hclip
  have posRate : 0≤comparisonRate α (β R) R := mul_nonneg (Real.rpow_nonneg hβr.le _) (Real.log_nonneg hr₁)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg posRate]
  apply lt_of_mul_lt_mul_left (a := c) _ hc.le
  linarith only [split,excess,hlow,hclip,hsmall,hcvg,htail]

end StablePAM.SectionFour
