import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import StablePAM.Windows.ParabolicWindow

/-! Reduction from any bounded critical budget to the small budget by parabolic scaling. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace StablePAM.SectionFour

/-- Subcriticality in dimension d permits a fixed dilation, independent of R and β,
that makes any prescribed finite budget fit the small-budget comparison. -/
theorem exists_budget_dilation {d : ℕ} {α A : ℝ} (hα : 1<α) (hd : (d:ℝ)*(α-1)/2<1) (hA : 0<A) :
    ∃ k w : ℝ, 1 ≤ k ∧ 0<w ∧ w^α=k^(d+2) ∧ k^d/w ≤ 1 ∧
      ∀ {β R : ℝ}, 0<β → k≤R → comparisonRate α β R ≤ A →
        (k^d/w)^α*comparisonRate α β R ≤ comparisonRate α (k^d/w*β) (k*R) ∧
        comparisonRate α (k^d/w*β) (k*R) ≤ comparisonBudget d α := by
  let e := 2-(d:ℝ)*(α-1)
  have he : 0<e := by dsimp [e]; linarith
  have hα0 := zero_lt_one.trans hα
  have htol := div_pos (comparisonBudget_pos (d := d) hα) (mul_pos (by norm_num : (0:ℝ)<2) hA)
  obtain ⟨k,hk,hks⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop he).eventually (gt_mem_nhds htol))).exists
  have hk0 := zero_lt_one.trans_le hk
  let w := k^(((d:ℝ)+2)/α)
  have hw : 0<w := Real.rpow_pos_of_pos hk0 _
  have hwα : w^α=k^(d+2) := by
    dsimp [w]; rw [← Real.rpow_mul hk0.le,div_mul_cancel₀ _ hα0.ne',← Real.rpow_natCast]; norm_cast
  have hcoef : (k^d/w)^α=k^(-e) := by
    rw [Real.div_rpow (pow_pos hk0 d).le hw.le,hwα,← Real.rpow_natCast k d,← Real.rpow_mul hk0.le,
      ← Real.rpow_natCast k (d+2),← Real.rpow_sub hk0]
    congr 1; dsimp [e]; push_cast; ring
  have hco : k^d/w≤1 := by
    by_contra! H
    have h := Real.one_lt_rpow H hα0
    rw [hcoef] at h
    exact h.not_ge (Real.rpow_le_one_of_one_le_of_nonpos hk (neg_nonpos.mpr he.le))
  refine ⟨k,w,hk,hw,hwα,hco,?_⟩
  intro β R hβ hR Hb
  have hr := hk0.trans_le hR
  have hℓ := Real.log_le_log hk0 hR
  have hkℓ := Real.log_nonneg hk
  have hβa := Real.rpow_nonneg hβ.le α
  have hca := Real.rpow_nonneg (div_nonneg (pow_pos hk0 d).le hw.le) α
  have hcost := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hA)).mp hks
  rw [← hcoef] at hcost
  simp only [comparisonRate,Real.mul_rpow (div_nonneg (pow_pos hk0 d).le hw.le) hβ.le,Real.log_mul hk0.ne' hr.ne']
  change β^α*Real.log R≤A at Hb
  constructor
  · linarith only [mul_nonneg (mul_nonneg hca hβa) hkℓ]
  · linarith only [mul_le_mul_of_nonneg_left hℓ (mul_nonneg hca hβa),mul_le_mul_of_nonneg_left Hb hca,hcost]

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β k w R t : ℝ}

theorem integral_fullWindowLaw_abs_dilation (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hk : 0<k) (hw : 0<w) (hwα : w^α=k^(d+2))
    (hβ : 0<β) (hr : 0<R) (ht : 0≤t) :
    (∫ x, |x| ∂fullWindowLaw (N.map (parabolicAtom d hk hw)) P α (k^d/w*β) (k*R) (k^2*t)) =
    (w*k^(-(d:ℝ)/α))*(∫ x, |x| ∂fullWindowLaw N P α β R t) := by
  rw [integral_fullWindowLaw continuous_abs.measurable,integral_fullWindowLaw continuous_abs.measurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_fullWindowAverage_parabolic hN hα hα2 hd hk hw hwα hβ hr ht] with ω hh using
    (show |fullWindowAverage α (k^d/w*β) (k*R) (k^2*t) ((N.map (parabolicAtom d hk hw)) ω)| = _ by
      rw [hh,abs_mul,abs_of_pos (mul_pos hw (Real.rpow_pos_of_pos hk _))])

theorem integral_sharpBoxLaw_abs_dilation {μ : Measure ℝ} (hα : 1<α) (hα2 : α<2) (hk : 0<k) (hw : 0<w)
    (hwα : w^α=k^(d+2)) (ht : 0<t) :
    (∫ x, |x| ∂sharpBoxLaw d α (k^2*t) μ) = (w*k^(-(d:ℝ)/α))*(∫ x, |x| ∂sharpBoxLaw d α t μ) := by
  let h := fun t : ℝ => stableNormalization α * (2:ℝ)^d*t
  have hα0 := zero_lt_one.trans hα
  have hx : 0<h t := by dsimp [h]; positivity [stableNormalization_pos hα hα2]
  have ha : (k^2)^(1/α)=w*k^(-(d:ℝ)/α) := by
    rw [show w=(w^α)^(1/α) by rw [← Real.rpow_mul hw.le,mul_one_div_cancel hα0.ne',Real.rpow_one],hwα,
      show k^(d+2)=k^((d:ℝ)+2) by norm_cast,← Real.rpow_mul hk.le,← Real.rpow_add hk,
      ← Real.rpow_natCast k 2,← Real.rpow_mul hk.le]
    push_cast
    congr 1; ring
  have hscale : (h (k^2*t))^(1/α) = (w*k^(-(d:ℝ)/α))*(h t)^(1/α) := by
    rw [show h (k^2*t)=k^2*h t by dsimp [h]; ring,Real.mul_rpow (sq_nonneg _) hx.le,ha]
  unfold sharpBoxLaw
  rw [integral_map (by fun_prop) continuous_abs.measurable.aestronglyMeasurable,integral_map (by fun_prop) continuous_abs.measurable.aestronglyMeasurable,
    ← integral_const_mul]; apply integral_congr_ae; apply ae_of_all; intro x
  change |h (k^2*t)^(1/α)*x|=_
  rw [hscale,mul_assoc,abs_mul,abs_of_pos (mul_pos hw (Real.rpow_pos_of_pos hk _))]

end StablePAM.SectionFour
