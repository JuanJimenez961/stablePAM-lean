import StablePAM.Noise.StandardStableLaw
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Stable averaging of an arbitrary Lipschitz observable, including nonsmooth tests. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal MeasureTheory
namespace StablePAM

noncomputable def stableSmooth (μ : Measure ℝ) (f : ℝ → ℝ) (σ x : ℝ) : ℝ :=
  ∫ y, f (x+σ*y) ∂μ

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
  (ha : 1 < α) {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
include hμ ha hf

lemma stableSmooth_integrable (σ x : ℝ) : Integrable (fun y => f (x+σ*y)) μ := by
  have hi := integrable_id_of_standardStableLaw hμ ha
  have hb := ((integrable_const (|f x|) (μ := μ)).add (hi.abs.const_mul |σ|))
  apply hb.mono' (hf.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  filter_upwards with y
  have e := hf.dist_le_mul (x+σ*y) x
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,add_sub_cancel_left,abs_mul] at e
  simpa [Real.norm_eq_abs] using (abs_le.mpr (by constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,le_abs_self (f x),neg_le_abs (f x)]) :
    |f (x+σ*y)| ≤ |f x|+|σ| * |y|)

lemma stableSmooth_lipschitz (σ : ℝ) : LipschitzWith 1 (stableSmooth μ f σ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x v
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,stableSmooth,← integral_sub
    (stableSmooth_integrable hμ ha hf σ x) (stableSmooth_integrable hμ ha hf σ v)]
  apply (abs_integral_le_integral_abs).trans
  have e := integral_mono ((stableSmooth_integrable hμ ha hf σ x).sub (stableSmooth_integrable hμ ha hf σ v)).abs
    (integrable_const (|x-v|) (μ := μ)) (fun y => ?_)
  · simpa using e
  · change |f (x+σ*y)-f (v+σ*y)| ≤ |x-v|
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,add_sub_add_right_eq_sub] using hf.dist_le_mul (x+σ*y) (v+σ*y)

theorem stableSmooth_sub_le (σ x : ℝ) : |stableSmooth μ f σ x - f x| ≤ |σ| * ∫ y, |y| ∂μ := by
  have hi := integrable_id_of_standardStableLaw hμ ha
  calc
    _ = |∫ y, f (x+σ*y)-f x ∂μ| := by rw [integral_sub (stableSmooth_integrable hμ ha hf σ x) (integrable_const _)]; simp [stableSmooth]
    _ ≤ ∫ y, |f (x+σ*y)-f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |σ| * |y| ∂μ := integral_mono ((stableSmooth_integrable hμ ha hf σ x).sub (integrable_const _)).abs
      (hi.abs.const_mul _) (fun y => by simpa [Real.dist_eq,abs_mul] using hf.dist_le_mul (x+σ*y) x)
    _ = _ := integral_const_mul ..

private lemma stableSmooth_ae_derivative {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∀ᵐ y ∂μ, DifferentiableAt ℝ f (x+σ*y) := by
  obtain ⟨C,hC⟩ := exists_bounded_density_of_standardStableLaw hμ (zero_lt_one.trans ha)
  have hac : μ ≪ volume := hC.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  have q := (quasiMeasurePreserving_add_left (volume : Measure ℝ) x).comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hσ.ne')
  exact (q.mono_left hac).tendsto_ae (hf.ae_differentiableAt (μ := volume))

/-- Spatial derivative of stable smoothing, for every Lipschitz test, at every x. -/
theorem stableSmooth_space_derivative {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (stableSmooth μ f σ) (∫ y, deriv f (x+σ*y) ∂μ) x := by
  let F := fun (v y : ℝ) => f (v+σ*y)
  have h (y : ℝ) : LipschitzOnWith (Real.nnabs 1) (fun v => F v y) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    simpa [F,Real.dist_eq] using hf.dist_le_mul (u+σ*y) (v+σ*y)
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := F) (F' := fun y => deriv f (x+σ*y))
    (bound := fun _ => (1:ℝ)) (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall (fun v =>
      (stableSmooth_integrable hμ ha hf σ v).aestronglyMeasurable)) (stableSmooth_integrable hμ ha hf σ x)
    (((measurable_deriv f).comp (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall h) (integrable_const _) ?_).2
  filter_upwards [stableSmooth_ae_derivative hμ ha hf hσ x] with y hy
  simpa [F,Function.comp_def] using hy.hasDerivAt.comp x ((hasDerivAt_id x).add_const (σ*y))

/-- Scale derivative under the integral, including nondifferentiable input tests. -/
theorem stableSmooth_scale_derivative {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun r => stableSmooth μ f r x) (∫ y, deriv f (x+σ*y) * y ∂μ) σ := by
  let F := fun (v y : ℝ) => f (x+v*y)
  have h (y : ℝ) : LipschitzOnWith (Real.nnabs |y|) (fun v => F v y) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    have e := hf.dist_le_mul (x+u*y) (x+v*y)
    simpa [F,Real.dist_eq,← sub_mul,abs_mul,mul_comm,← mul_sub] using e
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := F) (F' := fun y => deriv f (x+σ*y)*y)
    (bound := fun y => |y|) (univ_mem : univ ∈ 𝓝 σ)
    (Eventually.of_forall fun v => (stableSmooth_integrable hμ ha hf v x).aestronglyMeasurable)
    (stableSmooth_integrable hμ ha hf σ x) (((measurable_deriv f).comp (by fun_prop)).mul measurable_id).aestronglyMeasurable (Eventually.of_forall h)
    (integrable_id_of_standardStableLaw hμ ha).abs ?_).2
  filter_upwards [stableSmooth_ae_derivative hμ ha hf hσ x] with y hy
  simpa [F,Function.comp_def] using hy.hasDerivAt.comp σ (((hasDerivAt_id σ).mul_const y).const_add x)

theorem stableSmooth_scale_derivative_bound {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    |deriv (fun r => stableSmooth μ f r x) σ| ≤ ∫ y, |y| ∂μ := by
  rw [(stableSmooth_scale_derivative hμ ha hf hσ x).deriv]
  have hbound (y : ℝ) : |deriv f (x+σ*y)*y| ≤ |y| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) (norm_deriv_le_of_lipschitz hf)
  have hi := (integrable_id_of_standardStableLaw hμ ha).abs
  have hj : Integrable (fun y => deriv f (x+σ*y)*y) μ := hi.mono' (((measurable_deriv f).comp (by fun_prop)).mul measurable_id).aestronglyMeasurable (ae_of_all _ hbound)
  exact abs_integral_le_integral_abs.trans (integral_mono hj.abs hi hbound)
end
end StablePAM
