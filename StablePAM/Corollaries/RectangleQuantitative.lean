import StablePAM.Corollaries.RectangleRemoval
import StablePAM.Windows.QuantitativeSufficiency

/-! Manuscript Theorem 3.5, with the stable integral and the stochastic field on the same noise. -/
open MeasureTheory ProbabilityTheory Real
namespace StablePAM.SectionFour

theorem rectangle_quantitative_sufficiency {d : ℕ} (l u : Fin d → ℝ) (hl : l ≤ u) (hd : 1 ≤ d) {α p t : ℝ}
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β R : ℝ}, 0 < β → β ≤ 1 → Real.exp 1 ≤ R →
      α*sufficiencyCutoffExponent d α*(β^α*log R) ≤ 1 →
      ∀ {Z : Ω → ℝ}, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α R t) Z →
      (∫ ω, |rectangleFullAverage l u α β R t (N ω)-Z ω| ∂P) ≤ C*((β^α*log R)^(1/α)+R^(-1/α)) := by
  let c := sufficiencyCutoffExponent d α
  let L := rectangleRemainderConstant l u α p t
  let B := (Real.sqrt (α/(2-α))+2*α/(α-1))*((2*rectangleFaces l u*Real.sqrt (2/Real.pi))*t*Real.sqrt t)^(1/α)
  let T := 2*rectangleVolume l u*α*t/(α-1) + 2*(α/(α-1))*rectangleVolume l u*t
  let m := (α*c)^(1/α)
  have hα := zero_lt_one.trans ha
  have hc : 0 < c := by dsimp [c,sufficiencyCutoffExponent]; positivity [sub_pos.mpr ha]
  have hf := rectangleFaces_nonneg hl
  have hv := rectangleVolume_nonneg l u hl
  have hL : 0 ≤ L := rectangleRemainderConstant_nonneg l u hl ha ht.le
  have hB : 0 ≤ B := by dsimp [B]; positivity [sub_pos.mpr ha]
  have hT : 0 ≤ T := by dsimp [T]; positivity [sub_pos.mpr ha]
  have hm : 0 ≤ m := Real.rpow_nonneg (mul_nonneg hα.le hc.le) _
  refine ⟨1+L*(1+m)+B+T,by positivity,?_⟩
  intro Ω hΩ P hP N hN hmecke β R hβ hβ1 hR hbudget Z hZ
  let b := R^c
  let rate := β^α*log R
  have hR1 : 1 ≤ R := (Real.one_le_exp (zero_le_one : (0:ℝ) ≤ 1)).trans hR
  have hr := zero_lt_one.trans_le hR1
  have hlog : 1 ≤ log R := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR
  have hrate : 0 ≤ rate := mul_nonneg (Real.rpow_nonneg hβ.le _) (zero_le_one.trans hlog)
  have hb : 1 ≤ b := Real.one_le_rpow hR1 hc.le
  have hmark : α*β^α*log b = (α*c)*rate := by dsimp [b,rate]; rw [Real.log_rpow hr]; ring
  have htail : (R^((d:ℝ)/α)/b)^(α-1) = R^(-1/α) := by
    rw [show b = R^c from rfl,← Real.rpow_sub hr,← Real.rpow_mul hr.le]
    congr 1; dsimp [c,sufficiencyCutoffExponent]; field_simp; ring
  have hpow : β ≤ rate^(1/α) := by
    calc
      β = (β^α)^(1/α) := by rw [← Real.rpow_mul hβ.le,mul_one_div_cancel hα.ne',Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hβ.le _) (le_mul_of_one_le_right (Real.rpow_nonneg hβ.le _) hlog) (one_div_pos.mpr hα).le
  have h := rect_same_noise_cutoff_removal l u hl hmecke hd ha hp hp2 hpd hβ hβ1 hb (hmark.le.trans hbudget) hr ht hZ
  rw [hmark,Real.mul_rpow (mul_nonneg hα.le hc.le) hrate,htail] at h
  change _ ≤ L*(β+m*rate^(1/α))+B*R^(-1/α)+T*R^(-1/α) at h
  apply h.trans
  change _ ≤ (1+L*(1+m)+B+T)*(rate^(1/α)+R^(-1/α))
  have hratep := Real.rpow_nonneg hrate (1/α)
  have hRp := Real.rpow_nonneg hr.le (-1/α)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) hL, hratep,hRp,mul_nonneg hB hratep,mul_nonneg hT hratep,
    mul_nonneg hL hRp,mul_nonneg (mul_nonneg hL hm) hRp]

end StablePAM.SectionFour
