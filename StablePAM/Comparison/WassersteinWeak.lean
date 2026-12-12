import StablePAM.Comparison.WassersteinQuantile
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Convergence in the coupling-based real Wasserstein distance implies weak convergence. -/
open MeasureTheory Filter ENNReal
open scoped Topology NNReal
namespace StablePAM

theorem tendsto_probabilityMeasure_of_wassersteinOne {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ν : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hi : ∀ᶠ i in l, Integrable (fun x : ℝ => x) (ν i))
    (hj : Integrable (fun x : ℝ => x) μ)
    (h : Tendsto (fun i => wassersteinOne (ν i) μ) l (𝓝 0)) : Tendsto ν l (𝓝 μ) := by
  apply (tendsto_iff_forall_lipschitz_integral_tendsto).mpr
  intro f _ hf
  obtain ⟨L,hL⟩ := hf
  let k : ℝ := L+1
  have hk : 0 < k := by dsimp [k]; positivity
  let g : ℝ → ℝ := fun x => f x / k
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    simp only [g,NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,abs_div,abs_of_pos hk]
    apply (div_le_iff₀ hk).mpr
    have hh := hL.dist_le_mul x y
    simp only [Real.dist_eq] at hh
    dsimp [k]; linarith only [hh,abs_nonneg (x-y)]
  have hgl : Tendsto (fun i => ∫ x, g x ∂(ν i)) l (𝓝 (∫ x, g x ∂μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hi,h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with i hi' hW
    have hh := (lipschitz_integral_le_wassersteinOne hg (integrable_lipschitz_one hi' hg) (integrable_lipschitz_one hj hg)).trans_lt hW
    rw [Real.dist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp hh
  have he (m : Measure ℝ) : k*(∫ x, g x ∂m) = ∫ x, f x ∂m := by
    rw [← integral_const_mul]
    congr 1; funext x; dsimp [g]; field_simp
  simpa only [he] using hgl.const_mul k

/-- Weak convergence transfers across two varying laws whose coupling distances tend
to zero. Bounded Lipschitz tests suffice even when the limiting law lacks moments. -/
theorem tendsto_probabilityMeasure_of_wassersteinOne_close {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ ν : ι → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 ρ)) (h : Tendsto (fun i => wassersteinOne (μ i) (ν i)) l (𝓝 0)) :
    Tendsto ν l (𝓝 ρ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbd hf
  obtain ⟨L,hL⟩ := hf
  let k : ℝ := L+1
  have hk : 0<k := by dsimp [k]; positivity
  let g (x : ℝ) := f x/k
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    simp only [g,NNReal.coe_one,one_mul,Real.dist_eq,←sub_div,abs_div,abs_of_pos hk]
    apply (div_le_iff₀ hk).mpr
    have H := hL.dist_le_mul x y
    simp only [Real.dist_eq] at H
    dsimp [k]; linarith only [H,abs_nonneg (x-y)]
  let f' : BoundedContinuousFunction ℝ ℝ := ⟨⟨f,hL.continuous⟩,hbd⟩
  have hi (m : ProbabilityMeasure ℝ) : Integrable g m := (BoundedContinuousFunction.integrable (m : Measure ℝ) f').div_const k
  have hg0 : Tendsto (fun i => (∫ x, g x ∂(μ i)) - ∫ x, g x ∂(ν i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with i hi'
    simpa [Real.dist_eq] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp
      ((lipschitz_integral_le_wassersteinOne hg (hi (μ i)) (hi (ν i))).trans_lt hi')
  have he (m : ProbabilityMeasure ℝ) : k*(∫ x, g x ∂m) = ∫ x, f x ∂m := by
    rw [← integral_const_mul]; congr 1; funext x; dsimp [g]; field_simp
  have hf0 : Tendsto (fun i => (∫ x, f x ∂(μ i))-∫ x, f x ∂(ν i)) l (𝓝 0) := by
    simpa only [mul_sub,he,mul_zero] using hg0.const_mul k
  simpa only [show ∀ a b : ℝ, a-(a-b)=b by intros; ring,sub_zero] using ((tendsto_iff_forall_lipschitz_integral_tendsto.mp hμ) f hbd ⟨L,hL⟩).sub hf0

end StablePAM
