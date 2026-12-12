import StablePAM.Comparison.ComparisonRemainder
import StablePAM.Comparison.ComparisonStableGradient

/-! Absolute bound and spatial continuity of the one-sided stable generator from
the spatial gradient estimate alone. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
open scoped NNReal Topology
namespace StablePAM

theorem jump_majorant {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hd : Differentiable ℝ f)
    {L : ℝ≥0} (hL : LipschitzWith L (deriv f)) (x : ℝ) {z : ℝ} (hz : 0 < z) :
    ‖jumpRemainder f x z‖ ≤ z * min 2 ((L:ℝ)/2*z) := by
  rw [Real.norm_eq_abs,mul_min_of_nonneg _ _ hz.le]
  exact le_min (by linarith only [abs_jumpRemainder_linear hf x hz.le]) (by
    have h := abs_jumpRemainder_quadratic hd hL x hz.le
    linarith only [h])

theorem continuous_oneSidedGenerator {α : ℝ} (ha : 1 < α) (ha2 : α < 2)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hd : Differentiable ℝ f)
    {L : ℝ≥0} (hL : LipschitzWith L (deriv f)) : Continuous (oneSidedGenerator α f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun x => ∫ z, jumpRemainder f x z ∂levyMeasure α) (𝓝 x) (𝓝 _)
  apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => z * min 2 ((L:ℝ)/2*z))
  · exact Eventually.of_forall fun u => ((hf.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const |>.sub (continuous_id.mul continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun u => (ae_pos_levyMeasure α).mono fun z hz => jump_majorant hf hd hL u hz
  · exact integrable_mark_min ha ha2 (by norm_num) (by positivity)
  · exact ae_of_all _ fun z => (((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).sub
      (continuous_const.mul hL.continuous)).continuousAt.tendsto

theorem abs_oneSidedGenerator_bound {α : ℝ} (ha : 1 < α) (ha2 : α < 2)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hd : Differentiable ℝ f)
    {L : ℝ≥0} (hL : LipschitzWith L (deriv f)) (x : ℝ) :
    |oneSidedGenerator α f x| ≤ α/((2-α)*(α-1)) * 2^(2-α) * ((L:ℝ)/2)^(α-1) := by
  let B := (L:ℝ)/2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ α/((2-α)*(α-1)) := by positivity [zero_lt_one.trans ha,sub_pos.mpr ha,sub_pos.mpr ha2]
  let F := fun z : ℝ => z * min 2 (B*z)
  have hF := integrable_mark_min ha ha2 (by norm_num : (0:ℝ) ≤ 2) hB
  have hd' : Integrable (jumpRemainder f x) (levyMeasure α) := by
    simpa only [one_mul] using integrable_jumpRemainder ha ha2 zero_le_one hf hd hL x
  have eq : (∫ z, F z ∂levyMeasure α) = α/((2-α)*(α-1)) * 2^(2-α) * B^(α-1) := by
    have hp := ae_pos_levyMeasure α
    have hn : ∀ᵐ z ∂levyMeasure α, 0 ≤ F z := hp.mono fun z hz => mul_nonneg hz.le (le_min (by norm_num) (mul_nonneg hB hz.le))
    rw [integral_eq_lintegral_of_nonneg_ae hn hF.aestronglyMeasurable]
    have hh : (fun z => ENNReal.ofReal (F z)) =ᵐ[levyMeasure α] fun z => ENNReal.ofReal z *
        min (ENNReal.ofReal 2) (ENNReal.ofReal B * ENNReal.ofReal z) := by
      filter_upwards [hp] with z hz
      dsimp only [F]
      rw [ENNReal.ofReal_mul hz.le,ENNReal.ofReal_min,ENNReal.ofReal_mul hB]
    rw [lintegral_congr_ae hh,lintegral_mark_min ha ha2 (by norm_num) hB,
      ENNReal.toReal_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hC,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),ENNReal.toReal_ofReal hB]
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono_ae hd'.abs hF ((ae_pos_levyMeasure α).mono fun z hz => jump_majorant hf hd hL x hz)).trans_eq eq

namespace SectionFour
noncomputable def windowGeneratorConstant (d : ℕ) (α : ℝ) (μ : Measure ℝ) :=
  α/((2-α)*(α-1)) * 2^(2-α) * (windowGradientConstant d α μ/2)^(α-1)

theorem windowGeneratorConstant_nonneg (d : ℕ) {α : ℝ} (μ : Measure ℝ) (ha : 1 < α) (ha2 : α < 2) :
    0 ≤ windowGeneratorConstant d α μ := by
  unfold windowGeneratorConstant
  positivity [windowGradientConstant_nonneg d μ ha ha2,zero_lt_one.trans ha,sub_pos.mpr ha,sub_pos.mpr ha2]

theorem windowStableGenerator_bound_Ico {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hR : windowClockRadius d α t ≤ R)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hs : s ∈ Ico 0 t) (x : ℝ) :
    |windowStableGenerator d α R t μ f s x| ≤ windowGeneratorConstant d α μ * (t-s)^(-(α-1)/α) := by
  let K := windowGradientConstant d α μ
  have hK : 0 ≤ K := windowGradientConstant_nonneg d μ ha ha2
  have hτ := sub_pos.mpr hs.2
  have hσ := windowClockScale_pos hd ha.le (stableNormalization_pos ha ha2) hR hs.1 hs.2
  have e := abs_oneSidedGenerator_bound ha ha2 (stableSmooth_lipschitz hμ ha hf _)
    (fun x => (stableSmooth_space_derivative hμ ha hf hσ x).differentiableAt)
    (windowStableTest_gradient hd hμ ha ha2 hR hf hs) x
  refine e.trans_eq ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hK (Real.rpow_nonneg hτ.le _)),show K*(t-s)^(-1/α)/2 = (K/2)*(t-s)^(-1/α) by ring,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _),← Real.rpow_mul hτ.le,
    show (-1/α)*(α-1) = -(α-1)/α by ring]
  unfold windowGeneratorConstant
  ring

theorem windowStableGenerator_bound {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2) (hR : windowClockRadius d α t ≤ R)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hs : s ∈ Ioo 0 t) (x : ℝ) :
    |windowStableGenerator d α R t μ f s x| ≤ windowGeneratorConstant d α μ * (t-s)^(-(α-1)/α) :=
  windowStableGenerator_bound_Ico hd hμ ha ha2 hR hf ⟨hs.1.le, hs.2⟩ x

end SectionFour
end StablePAM
