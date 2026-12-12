/-
The Lévy measure `ν_α(dz) = α z^{-1-α} dz` on `(0, ∞)` and the first moments

    m_{(a,b]} = β ∫_{(a,b]} z ν_α(dz) = αβ/(α-1) (a^{1-α} - b^{1-α}),
    m_{(a,∞)} = β ∫_{(a,∞)} z ν_α(dz) = αβ/(α-1) a^{1-α}.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ENNReal Set Real

namespace StablePAM

/-- The Lévy measure `ν_α(dz) = α z^{-1-α} dz` on `(0, ∞)`. -/
noncomputable def levyMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun z => ENNReal.ofReal (α * z ^ (-1 - α))

instance (α : ℝ) : SFinite (levyMeasure α) := by
  unfold levyMeasure
  infer_instance

/-- The weight `β z 1_{(a,b]}(z)` of an atom with mark `z`. -/
noncomputable def weight (β a b : ℝ) (z : ℝ) : ℝ≥0∞ :=
  (Ioc a b).indicator (fun z => ENNReal.ofReal (β * z)) z

/-- The weight `β z 1_{(a,∞)}(z)` of an atom with mark `z`. -/
noncomputable def weightTop (β a : ℝ) (z : ℝ) : ℝ≥0∞ :=
  (Ioi a).indicator (fun z => ENNReal.ofReal (β * z)) z

lemma measurable_weight (β a b : ℝ) : Measurable (weight β a b) :=
  (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (β * z)).indicator measurableSet_Ioc

lemma measurable_weightTop (β a : ℝ) : Measurable (weightTop β a) :=
  (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (β * z)).indicator measurableSet_Ioi

lemma weight_le_weightTop (β a b : ℝ) : weight β a b ≤ weightTop β a := fun z =>
  indicator_le_indicator_of_subset Ioc_subset_Ioi_self (fun _ => zero_le) z

/-- `m_{(a,b]} = αβ/(α-1) (a^{1-α} - b^{1-α})`. -/
noncomputable def mass (α β a b : ℝ) : ℝ := α * β / (α - 1) * (a ^ (1 - α) - b ^ (1 - α))

/-- `m_{(a,∞)} = αβ/(α-1) a^{1-α}`. -/
noncomputable def massTop (α β a : ℝ) : ℝ := α * β / (α - 1) * a ^ (1 - α)

lemma massTop_nonneg {α β a : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) : 0 ≤ massTop α β a :=
  mul_nonneg (div_nonneg (mul_nonneg (by linarith) hβ) (by linarith)) (rpow_nonneg ha.le _)

lemma mass_nonneg {α β a b : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ mass α β a b :=
  mul_nonneg (div_nonneg (mul_nonneg (by linarith) hβ) (by linarith))
    (sub_nonneg.mpr (rpow_le_rpow_of_nonpos ha hab (by linarith)))

lemma mass_add_massTop (α β a b : ℝ) : mass α β a b + massTop α β b = massTop α β a := by
  unfold mass massTop
  ring

/-- Integration of `β z 1_I(z)` against `ν_α`, for `I ⊆ (0, ∞)`. -/
lemma lintegral_indicator_levyMeasure {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0) :
    ∫⁻ z, I.indicator (fun z => ENNReal.ofReal (β * z)) z ∂(levyMeasure α)
      = ∫⁻ z in I, ENNReal.ofReal (α * β * z ^ (-α)) := by
  have hdens : Measurable fun z : ℝ => ENNReal.ofReal (α * z ^ (-1 - α)) := by fun_prop
  have hind : Measurable (I.indicator fun z : ℝ => ENNReal.ofReal (β * z)) :=
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (β * z)).indicator hI
  unfold levyMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hind]
  have e : ∀ z : ℝ, ((fun z => ENNReal.ofReal (α * z ^ (-1 - α)))
        * I.indicator fun z => ENNReal.ofReal (β * z)) z
      = I.indicator (fun z => ENNReal.ofReal (α * β * z ^ (-α))) z := by
    intro z
    by_cases hz : z ∈ I
    · have hz0 : 0 < z := hI0 hz
      simp only [Pi.mul_apply, indicator_of_mem hz]
      rw [← ENNReal.ofReal_mul (mul_nonneg hα (rpow_nonneg hz0.le _))]
      congr 1
      have h1 : z ^ (-α) = z ^ (-1 - α) * z := by
        have h := rpow_add hz0 (-1 - α) 1
        rw [Real.rpow_one] at h
        rw [← h]
        congr 1
        ring
      rw [h1]
      ring
    · simp only [Pi.mul_apply, indicator_of_notMem hz, mul_zero]
  simp_rw [e]
  rw [lintegral_indicator hI, Measure.restrict_restrict hI, inter_eq_left.mpr hI0]

/-- `β ∫_{(a,b]} z ν_α(dz) = m_{(a,b]}`. -/
theorem lintegral_weight {α β a b : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ z, weight β a b z ∂(levyMeasure α) = ENNReal.ofReal (mass α β a b) := by
  have hα0 : 0 ≤ α := by linarith
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => (not_le.mpr ha) h.1
  have hint : IntervalIntegrable (fun z : ℝ => α * β * z ^ (-α)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
  unfold weight
  rw [lintegral_indicator_levyMeasure hα0 β measurableSet_Ioc
      (fun z hz => ha.trans hz.1),
    ← ofReal_integral_eq_lintegral_ofReal hint.1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz =>
        mul_nonneg (mul_nonneg hα0 hβ) (rpow_nonneg (ha.trans hz.1).le _))),
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  congr 1
  unfold mass
  have h1 : -α + 1 = 1 - α := by ring
  have h2 : (1 - α) ≠ 0 := by linarith
  have h3 : (α - 1) ≠ 0 := by linarith
  rw [h1]
  field_simp
  ring

/-- `β ∫_{(a,∞)} z ν_α(dz) = m_{(a,∞)}`. -/
theorem lintegral_weightTop {α β a : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) :
    ∫⁻ z, weightTop β a z ∂(levyMeasure α) = ENNReal.ofReal (massTop α β a) := by
  have hα0 : 0 ≤ α := by linarith
  have hint : IntegrableOn (fun z : ℝ => α * β * z ^ (-α)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) ha).const_mul _
  unfold weightTop
  rw [lintegral_indicator_levyMeasure hα0 β measurableSet_Ioi (fun z hz => ha.trans hz),
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz =>
        mul_nonneg (mul_nonneg hα0 hβ) (rpow_nonneg (ha.trans hz).le _))),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) ha]
  congr 1
  unfold massTop
  have h1 : -α + 1 = 1 - α := by ring
  have h2 : (1 - α) ≠ 0 := by linarith
  have h3 : (α - 1) ≠ 0 := by linarith
  rw [h1]
  field_simp
  ring

end StablePAM

#print axioms StablePAM.lintegral_weight
#print axioms StablePAM.lintegral_weightTop
