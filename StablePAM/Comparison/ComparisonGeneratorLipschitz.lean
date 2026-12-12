import StablePAM.Comparison.ComparisonSmoothGenerator
import StablePAM.Comparison.WindowComparisonBounds

/-! The generator Lipschitz estimate from splitting the stable increment in half. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal
namespace StablePAM

noncomputable def densityGradientMass (μ : Measure ℝ) := ∫ y, |deriv (stableDensity μ) y|

noncomputable def generatorScaleConstant (α : ℝ) (μ : Measure ℝ) :=
  α/((2-α)*(α-1)) * 2^(2-α) * (densityGradientMass μ/2)^(α-1)

noncomputable def generatorLipScaleConstant (α : ℝ) (μ : Measure ℝ) :=
  2*generatorScaleConstant α μ*densityGradientMass μ

theorem densityGradientMass_nonneg (μ : Measure ℝ) : 0 ≤ densityGradientMass μ :=
  integral_nonneg fun _ => abs_nonneg _

theorem generatorScaleConstant_nonneg {α : ℝ} (μ : Measure ℝ) (ha : 1 < α) (ha2 : α < 2) :
    0 ≤ generatorScaleConstant α μ := by
  unfold generatorScaleConstant
  positivity [densityGradientMass_nonneg μ,zero_lt_one.trans ha,sub_pos.mpr ha,sub_pos.mpr ha2]

theorem generatorLipScaleConstant_nonneg {α : ℝ} (μ : Measure ℝ) (ha : 1 < α) (ha2 : α < 2) :
    0 ≤ generatorLipScaleConstant α μ := by
  unfold generatorLipScaleConstant
  positivity [densityGradientMass_nonneg μ,generatorScaleConstant_nonneg μ ha ha2]

theorem stableSmooth_generator_bound_scale {α σ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hσ : 0 < σ) (x : ℝ) :
    |oneSidedGenerator α (stableSmooth μ f σ) x| ≤ generatorScaleConstant α μ * σ^(1-α) := by
  have h := abs_oneSidedGenerator_bound ha ha2 (stableSmooth_lipschitz hμ ha hf _)
    (fun y => (stableSmooth_space_derivative hμ ha hf hσ y).differentiableAt)
    (stableSmooth_gradient_lipschitz hμ ha hf hσ) x
  have hD := densityGradientMass_nonneg μ
  have h' : 0 ≤ densityGradientMass μ/σ := div_nonneg hD hσ.le
  change |oneSidedGenerator α (stableSmooth μ f σ) x| ≤ _ * (((densityGradientMass μ/σ).toNNReal:ℝ)/2)^(α-1) at h
  rw [Real.coe_toNNReal _ h'] at h
  refine h.trans_eq ?_
  change _ * (densityGradientMass μ/σ/2)^(α-1) = _
  rw [show densityGradientMass μ/σ/2 = (densityGradientMass μ/2)/σ by ring,
    Real.div_rpow (by positivity) hσ.le,show 1-α = -(α-1) by ring,Real.rpow_neg hσ.le]
  unfold generatorScaleConstant
  ring

/-- For any unit-Lipschitz input, the entire one-sided generator of the stable smoothing
is Lipschitz with constant proportional to σ⁻ᵅ. -/
theorem stableSmooth_generator_lipschitz_scale {α σ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hσ : 0 < σ) : LipschitzWith ((generatorLipScaleConstant α μ/σ^α).toNNReal)
      (oneSidedGenerator α (stableSmooth μ f σ)) := by
  let r := σ/(2:ℝ)^(1/α)
  let g := stableSmooth μ f r
  let H := oneSidedGenerator α g
  let A := generatorScaleConstant α μ
  have ha0 := zero_lt_one.trans ha
  have hr : 0 < r := div_pos hσ (Real.rpow_pos_of_pos (by norm_num) _)
  have hrs : r^α = σ^α/2 := by
    rw [show r = σ/(2:ℝ)^(1/α) from rfl,Real.div_rpow hσ.le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div_mul_cancel ha0.ne',Real.rpow_one]
  have hsum : r^α+r^α = σ^α := by rw [hrs]; ring
  have hg : LipschitzWith 1 g := stableSmooth_lipschitz hμ ha hf _
  have hgd : Differentiable ℝ g := fun y => (stableSmooth_space_derivative hμ ha hf hr y).differentiableAt
  have hgL := stableSmooth_gradient_lipschitz hμ ha hf hr
  have hc : Continuous H := continuous_oneSidedGenerator ha ha2 hg hgd hgL
  have hA : 0 ≤ A := generatorScaleConstant_nonneg μ ha ha2
  have hb : 0 ≤ A*r^(1-α) := mul_nonneg hA (Real.rpow_nonneg hr.le _)
  have hH (x : ℝ) : ‖H x‖ ≤ A*r^(1-α) := stableSmooth_generator_bound_scale hμ ha ha2 hf hr x
  have e : oneSidedGenerator α (stableSmooth μ f σ) = stableSmooth μ H r := by
    have hsm : stableSmooth μ g r = stableSmooth μ f σ :=
      funext (stableSmooth_compose hμ ha hf hr.le hr.le hσ.le hsum)
    rw [← hsm]
    exact funext (generator_commutes_stableSmooth hμ ha ha2 hg hgd hgL hr)
  rw [e]
  have h := stableSmooth_bounded_lipschitz hμ ha hr hc.measurable hb hH
  have he : A*r^(1-α)*densityGradientMass μ/r = generatorLipScaleConstant α μ/σ^α := by
    rw [Real.rpow_sub hr,Real.rpow_one,hrs]
    unfold generatorLipScaleConstant
    change _ = 2*A*densityGradientMass μ / σ^α
    field_simp [hr.ne', (Real.rpow_pos_of_pos hσ α).ne']
  change LipschitzWith (A*r^(1-α)*densityGradientMass μ/r).toNNReal (stableSmooth μ H r) at h
  rwa [he] at h

namespace SectionFour

noncomputable def windowGeneratorLipConstant (d : ℕ) (α : ℝ) (μ : Measure ℝ) :=
  generatorLipScaleConstant α μ / (stableNormalization α * (2:ℝ)^(d-1))

theorem windowGeneratorLipConstant_nonneg (d : ℕ) {α : ℝ} (μ : Measure ℝ) (ha : 1 < α) (ha2 : α < 2) :
    0 ≤ windowGeneratorLipConstant d α μ := by
  unfold windowGeneratorLipConstant
  positivity [generatorLipScaleConstant_nonneg μ ha ha2,stableNormalization_pos ha ha2]

theorem windowStableGenerator_lipschitz_Ico {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hR : windowClockRadius d α t ≤ R)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hs : s ∈ Ico 0 t) :
    LipschitzWith (windowGeneratorLipConstant d α μ * (t-s)^(-1:ℝ)).toNNReal
      (windowStableGenerator d α R t μ f s) := by
  let c := stableNormalization α
  let σ := windowClockScale d α c R t s
  let A := c*(2:ℝ)^(d-1)
  have hc := stableNormalization_pos ha ha2
  have hA : 0 < A := mul_pos hc (by positivity)
  have hτ := sub_pos.mpr hs.2
  have hα0 := zero_lt_one.trans ha
  have hσ : 0 < σ := windowClockScale_pos hd ha.le hc hR hs.1 hs.2
  have h := (windowClockScale_bounds hd ha.le hc hR hs.1 hs.2.le).1
  have hle : A*(t-s) ≤ σ^α := by
    have H := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hτ.le _)) h hα0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hτ.le _),← Real.rpow_mul hA.le,
      ← Real.rpow_mul hτ.le,one_div_mul_cancel hα0.ne',Real.rpow_one,Real.rpow_one] at H
    exact H
  apply (stableSmooth_generator_lipschitz_scale hμ ha ha2 hf hσ).weaken
  apply Real.toNNReal_mono
  calc
    _ ≤ generatorLipScaleConstant α μ/(A*(t-s)) := div_le_div_of_nonneg_left
      (generatorLipScaleConstant_nonneg μ ha ha2) (mul_pos hA hτ) hle
    _ = _ := by
      rw [Real.rpow_neg_one]
      change _ = generatorLipScaleConstant α μ/A*(t-s)⁻¹
      rw [div_mul_eq_div_div,div_eq_mul_inv (generatorLipScaleConstant α μ/A)]

theorem windowStableGenerator_lipschitz {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hR : windowClockRadius d α t ≤ R)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hs : s ∈ Ioo 0 t) :
    LipschitzWith (windowGeneratorLipConstant d α μ * (t-s)^(-1:ℝ)).toNNReal
      (windowStableGenerator d α R t μ f s) :=
  windowStableGenerator_lipschitz_Ico hd hμ ha ha2 hR hf ⟨hs.1.le, hs.2⟩

end SectionFour
end StablePAM
