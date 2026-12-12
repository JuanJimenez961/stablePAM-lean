import StablePAM.Noise.JointStableScaling
import StablePAM.Corollaries.RectangleWindow

/-! Joint scale invariance and the marginal stable laws of rectangular noise integrals. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α R t : ℝ}

theorem rectangleSharp_scale (l u : Fin d → ℝ) (hR : 0<R) :
    rectangleSharpAmplitude l u α R t = scaledNoiseAmplitude R⁻¹ (R^(-(d:ℝ)/α))
      (rectangleSharpAmplitude l u α 1 t) := by
  funext q
  have hmem : (R⁻¹ • q.2) ∈ scaledRectangle l u 1 ↔ q.2 ∈ scaledRectangle l u R := by
    simp only [scaledRectangle,mem_Icc,Pi.le_def,Pi.smul_apply,smul_eq_mul,one_mul,← div_eq_inv_mul,
      le_div_iff₀ hR,div_le_iff₀ hR,mul_comm _ R]
  have he : (q.1,R⁻¹ • q.2) ∈ (Ioo 0 t) ×ˢ scaledRectangle l u 1 ↔ q ∈ (Ioo 0 t) ×ˢ scaledRectangle l u R :=
    and_congr_right fun _ => hmem
  unfold scaledNoiseAmplitude rectangleSharpAmplitude
  by_cases h : q ∈ (Ioo 0 t) ×ˢ scaledRectangle l u R
  · rw [indicator_of_mem h,indicator_of_mem (he.mpr h),Real.one_rpow,mul_one]
  · rw [indicator_of_notMem h,indicator_of_notMem (he.not.mpr h),mul_zero]

/-- An actual stable integral on the supplied noise for every nonnegative time and every
positive radius. The scale uses the Lebesgue volume of the original rectangle. -/
theorem exists_rectangleSharpIntegral (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (l u : Fin d → ℝ) (hl : l ≤ u) (hR : 0<R) (ht : 0≤t) :
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α R t) Z ∧
      P.map Z = (standardStableLaw α ha ha2).map (((stableNormalization α*rectangleVolume l u*t)^(1/α))*·) := by
  let p := (α+2)/2
  have hp : α<p := by dsimp [p]; linarith
  have hp2 : p<2 := by dsimp [p]; linarith
  have ha0 := zero_lt_one.trans ha
  obtain ⟨Z,hZm,hZi,hZl,_,hz⟩ := exists_detStableIntegral (isStandardStableLaw_standardStableLaw ha ha2)
    hN ha hp hp2 (measurable_rectangleSharpAmplitude l u)
    (rectangleSharpAmplitude_nonneg l u hR.le)
    (by simpa only [Real.rpow_one] using integrable_rectangleSharp_rpow (α := α) l u hl hR ht zero_lt_one)
    (integrable_rectangleSharp_rpow l u hl hR ht ha0) (integrable_rectangleSharp_rpow l u hl hR ht (ha0.trans hp))
  refine ⟨Z,⟨hZm,hZi,hZl⟩,?_⟩
  have he := rectangleSharp_integral (α := α) l u hl hR ht ha0
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rectangleSharp_rpow l u hl hR ht ha0)
    (ae_of_all _ fun q => Real.rpow_nonneg (rectangleSharpAmplitude_nonneg l u hR.le q) α)] at he
  rw [← Real.rpow_mul hR.le,div_mul_cancel₀ _ ha0.ne',Real.rpow_neg hR.le,Real.rpow_natCast,
    ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hR.ne'),one_mul] at he
  have hi := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg fun q => Real.rpow_nonneg (rectangleSharpAmplitude_nonneg l u hR.le q) α),
    ENNReal.toReal_ofReal (mul_nonneg (rectangleVolume_nonneg l u hl) ht)] at hi
  rw [hi,← mul_assoc] at hz
  exact hz

theorem joint_rectangleSharp_law {J : Type*} [Fintype J] (hN : SatisfiesMecke N P (intensity d α))
    (ha : 0<α) (hR : 0<R) (l u : J → Fin d → ℝ) (t : J → ℝ) {X Y : Ω → J → ℝ}
    (hX : ∀ j, IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α R (t j)) (fun ω => X ω j))
    (hY : ∀ j, IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α 1 (t j)) (fun ω => Y ω j)) :
    P.map X = P.map Y := by
  apply joint_detStableIntegral_spatial_law hN ha.le (inv_pos.mpr hR) (Real.rpow_pos_of_pos hR _)
    (g := fun j => rectangleSharpAmplitude (l j) (u j) α 1 (t j))
  · rw [← Real.rpow_mul hR.le,div_mul_cancel₀ _ ha.ne',Real.rpow_neg hR.le,Real.rpow_natCast,inv_pow]
  · exact fun j => measurable_rectangleSharpAmplitude _ _
  · exact fun j => rectangleSharpAmplitude_nonneg _ _ zero_le_one
  · exact fun j => (rectangleSharp_scale (l j) (u j) hR) ▸ hX j
  · exact hY

end StablePAM.SectionFour
