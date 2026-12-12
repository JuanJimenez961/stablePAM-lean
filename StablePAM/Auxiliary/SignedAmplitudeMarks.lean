import StablePAM.Auxiliary.AmplitudeBound
import StablePAM.Comparison.ComparisonMarks
import StablePAM.Noise.CompensatedSecondMoment

/-! The exact low/high mark estimates for a signed amplitude and an arbitrary set of marks. -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour

noncomputable def signedMark (I : Set ℝ) (f z : ℝ) : ℝ := I.indicator (fun z' => f*z') z

theorem signed_mark_threshold {α θ : ℝ} (ha : 1 < α) (ha2 : α < 2) (hθ : 0 < θ) (I : Set ℝ) (f : ℝ) :
    (∫⁻ z, ‖if |signedMark I f z| ≤ θ then signedMark I f z else 0‖ₑ ^ (2:ℕ) ∂levyMeasure α) ≤
      ENNReal.ofReal (α/(2-α)*θ^(2-α)) * ENNReal.ofReal (|f|^α) ∧
    (∫⁻ z, ‖if |signedMark I f z| ≤ θ then 0 else signedMark I f z‖ₑ ∂levyMeasure α) ≤
      ENNReal.ofReal (α/(α-1)*θ^(1-α)) * ENNReal.ofReal (|f|^α) := by
  classical
  have ha0 := zero_lt_one.trans ha
  by_cases hf : f=0
  · simp [hf,signedMark,Real.zero_rpow ha0.ne',hθ.le]
  let c := |f|
  have hc : 0 < c := abs_pos.mpr hf
  let lower := (Ioc 0 θ).indicator (fun z : ℝ => ENNReal.ofReal (z^(2:ℝ)))
  let upper := (Ioi θ).indicator ENNReal.ofReal
  have m1 : Measurable lower := (measurable_id.pow_const (2:ℝ)).ennreal_ofReal.indicator measurableSet_Ioc
  have m2 : Measurable upper := ENNReal.measurable_ofReal.indicator measurableSet_Ioi
  have e {v : ℝ → ℝ≥0∞} (hm : Measurable v) :
      (∫⁻ z, v (c*z) ∂levyMeasure α) = (∫⁻ z, v z ∂levyMeasure α)*ENNReal.ofReal (c^α) := by
    calc
      _ = ∫⁻ z, v z ∂(levyMeasure α).map (c*·) := (lintegral_map hm (measurable_const.mul measurable_id : Measurable (c*·))).symm
      _ = _ := by rw [map_mul_levyMeasure ha0.le hc,lintegral_smul_measure,smul_eq_mul,mul_comm]
  have lo : (∫⁻ z, lower (c*z) ∂levyMeasure α) = ENNReal.ofReal (α/(2-α)*θ^(2-α))*ENNReal.ofReal (c^α) := by
    rw [e m1,show (∫⁻ z, lower z ∂levyMeasure α) = _ from (lintegral_indicator measurableSet_Ioc _).trans (lintegral_levy_small_power ha0.le ha2 hθ)]
  have hi : (∫⁻ z, upper (c*z) ∂levyMeasure α) = ENNReal.ofReal (α/(α-1)*θ^(1-α))*ENNReal.ofReal (c^α) := by
    rw [e m2,show (∫⁻ z, upper z ∂levyMeasure α) = _ from (lintegral_indicator measurableSet_Ioi _).trans (lintegral_levy_large_one ha hθ)]
  constructor
  · apply le_trans _ lo.le
    apply lintegral_mono_ae
    filter_upwards [ae_pos_levyMeasure α] with z hz
    by_cases hI : z ∈ I
    · rw [signedMark,indicator_of_mem hI,abs_mul,abs_of_pos hz]
      change ‖if c*z ≤ θ then f*z else 0‖ₑ ^ (2:ℕ) ≤ _
      by_cases h : c*z ≤ θ
      · dsimp only [lower]
        rw [ite_eq_left h,indicator_of_mem (show c*z ∈ Ioc 0 θ from ⟨mul_pos hc hz,h⟩),Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos hz,
          ← ENNReal.ofReal_pow (mul_pos hc hz).le,Real.rpow_two]
      · simp [h]
    · simp [signedMark,indicator_of_notMem hI]
  · apply le_trans _ hi.le
    apply lintegral_mono_ae
    filter_upwards [ae_pos_levyMeasure α] with z hz
    by_cases hI : z ∈ I
    · rw [signedMark,indicator_of_mem hI,abs_mul,abs_of_pos hz]
      change ‖if c*z ≤ θ then 0 else f*z‖ₑ ≤ _
      by_cases h : c*z ≤ θ
      · simp [h]
      · dsimp only [upper]
        rw [ite_eq_right h,indicator_of_mem (show c*z ∈ Ioi θ from lt_of_not_ge h),Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos hz]
    · simp [signedMark,indicator_of_notMem hI]

end StablePAM.SectionFour
