import StablePAM.Noise.StableSupport
import StablePAM.Noise.StableLawRegularity

/-! The standard spectrally positive stable law charges every open interval for α > 1. -/
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory
namespace StablePAM

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

theorem IsStandardStableLaw.unique {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hμ : IsStandardStableLaw α μ) (hν : IsStandardStableLaw α ν) : μ = ν :=
  Measure.ext_of_charFun (funext fun t => (hμ t).trans (hν t).symm)

theorem isOpenPosMeasure_of_standardStableLaw (h : IsStandardStableLaw α μ) (ha : 1 < α) :
    μ.IsOpenPosMeasure := by
  let r := (2:ℝ)^(-(1/α))
  have ha0 := zero_lt_one.trans ha
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (one_div_pos.mpr ha0))
  have h2r : 1 < 2*r := by
    have he : (2:ℝ)*r = 2^(1-(1/α)) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_one]
    rw [he]
    exact Real.one_lt_rpow (by norm_num) (sub_pos.mpr ((div_lt_one ha0).mpr ha))
  have hra : r^α = (1/2:ℝ) := by
    dsimp [r]; rw [← Real.rpow_mul (by norm_num),show -(1/α)*α = -1 by field_simp]
    norm_num
  refine isOpenPosMeasure_of_stable_sum hr hr1 h2r ?_ (integrable_id_of_standardStableLaw h ha) ?_
  · apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_mul,charFun_conv,h (r*t),h t,← Complex.exp_add]
    congr 1
    have hsign : Real.sign (r*t) = Real.sign t := by
      rcases lt_trichotomy t 0 with ht|rfl|ht
      · rw [Real.sign_of_neg ht,Real.sign_of_neg (mul_neg_of_pos_of_neg hr ht)]
      · simp
      · rw [Real.sign_of_pos ht,Real.sign_of_pos (mul_pos hr ht)]
    rw [abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg t),hra,hsign]
    push_cast
    ring
  · intro e
    have hh := norm_charFun_standardStableLaw h 1
    rw [e] at hh
    simp at hh
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)).ne' hh
end StablePAM
