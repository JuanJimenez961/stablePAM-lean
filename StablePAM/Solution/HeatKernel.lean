/-
The heat kernel on `ℝ^d = Fin d → ℝ`:

    ρ_t(x - y) = ∏_i (2πt)^{-1/2} exp(-(x_i - y_i)^2 / (2t)) = (2πt)^{-d/2} exp(-|x - y|^2 / (2t)).

Main results: `heat_lintegral_eq_one` (`∫ ρ_t(x - y) dy = 1`), `heat_chapman_kolmogorov`
(`∫ ρ_s(x - z) ρ_t(z - y) dz = ρ_{s+t}(x - y)`), and `isTransitionDensity_heat`.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import StablePAM.Solution.Cutoff

open MeasureTheory ENNReal Real

namespace StablePAM

/-! ### Dimension one -/

/-- The one-dimensional heat kernel `(2πt)^{-1/2} exp(-u^2/(2t))`. -/
noncomputable def heat1 (t u : ℝ) : ℝ := (√(2 * π * t))⁻¹ * exp (-u ^ 2 / (2 * t))

lemma heat1_nonneg (t u : ℝ) : 0 ≤ heat1 t u :=
  mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (exp_pos _).le

lemma measurable_heat1 : Measurable fun q : ℝ × ℝ => heat1 q.1 q.2 := by
  unfold heat1
  fun_prop

lemma heat1_eq {t : ℝ} (u : ℝ) :
    heat1 t u = (√(2 * π * t))⁻¹ * exp (-(1 / (2 * t)) * u ^ 2) := by
  unfold heat1
  congr 2
  ring

lemma integrable_heat1_sub_left {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable fun u : ℝ => heat1 t (x - u) := by
  have hb : (0 : ℝ) < 1 / (2 * t) := by positivity
  have h := ((integrable_exp_neg_mul_sq hb).comp_sub_left x).const_mul (√(2 * π * t))⁻¹
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [heat1_eq]

lemma integral_heat1_sub_left {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ u : ℝ, heat1 t (x - u) = 1 := by
  have hb : (0 : ℝ) < 1 / (2 * t) := by positivity
  simp only [heat1_eq]
  rw [integral_const_mul, integral_sub_left_eq_self (fun u : ℝ => exp (-(1 / (2 * t)) * u ^ 2)),
    integral_gaussian]
  have e : π / (1 / (2 * t)) = 2 * π * t := by
    field_simp
  rw [e]
  exact inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne'

/-- Completing the square in the exponent. -/
lemma heat1_mul_heat1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y u : ℝ) :
    heat1 s (x - u) * heat1 t (u - y)
      = heat1 (s + t) (x - y) * ((√(π / ((s + t) / (2 * s * t))))⁻¹
          * exp (-((s + t) / (2 * s * t)) * (u - (t * x + s * y) / (s + t)) ^ 2)) := by
  have hst : 0 < s + t := by positivity
  have hsq : √(2 * π * s) * √(2 * π * t)
      = √(2 * π * (s + t)) * √(π / ((s + t) / (2 * s * t))) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hexp : -(x - u) ^ 2 / (2 * s) + -(u - y) ^ 2 / (2 * t)
      = -(x - y) ^ 2 / (2 * (s + t))
        + -((s + t) / (2 * s * t)) * (u - (t * x + s * y) / (s + t)) ^ 2 := by
    field_simp
    ring
  unfold heat1
  rw [mul_mul_mul_comm, ← exp_add, hexp, exp_add, ← mul_inv, hsq, mul_inv]
  ring

lemma integrable_heat1_mul_heat1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable fun u : ℝ => heat1 s (x - u) * heat1 t (u - y) := by
  have hb : (0 : ℝ) < (s + t) / (2 * s * t) := by positivity
  have h := (((integrable_exp_neg_mul_sq hb).comp_sub_right ((t * x + s * y) / (s + t))).const_mul
    (√(π / ((s + t) / (2 * s * t))))⁻¹).const_mul (heat1 (s + t) (x - y))
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [heat1_mul_heat1 hs ht]

/-- Chapman–Kolmogorov in dimension one. -/
lemma integral_heat1_mul_heat1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    ∫ u : ℝ, heat1 s (x - u) * heat1 t (u - y) = heat1 (s + t) (x - y) := by
  have hb : (0 : ℝ) < (s + t) / (2 * s * t) := by positivity
  simp only [heat1_mul_heat1 hs ht]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ => exp (-((s + t) / (2 * s * t)) * u ^ 2)),
    integral_gaussian, inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne', mul_one]

/-! ### Dimension `d` -/

variable {d : ℕ}

/-- The heat kernel on `ℝ^d`, with values in `[0, ∞]`: `heat t x y = ρ_t(x - y)`. -/
noncomputable def heat (t : ℝ) (x y : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, heat1 t (x i - y i))

/-- The closed form `(2πt)^{-d/2} exp(-|x - y|^2 / (2t))`. -/
lemma heat_eq (t : ℝ) (x y : Fin d → ℝ) :
    heat t x y = ENNReal.ofReal
      ((√(2 * π * t))⁻¹ ^ d * exp (-(∑ i, (x i - y i) ^ 2) / (2 * t))) := by
  unfold heat heat1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

lemma measurable_heat :
    Measurable fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => heat q.1 q.2.1 q.2.2 := by
  have h1 : ∀ i : Fin d, Measurable fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
      heat1 q.1 (q.2.1 i - q.2.2 i) := by
    intro i
    have h := measurable_heat1.comp (by fun_prop :
      Measurable fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => (q.1, q.2.1 i - q.2.2 i))
    exact h
  have h2 : Measurable fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
      ∏ i, heat1 q.1 (q.2.1 i - q.2.2 i) :=
    Finset.measurable_prod _ fun i _ => h1 i
  exact ENNReal.measurable_ofReal.comp h2

lemma heat_lintegral_eq_one {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) : ∫⁻ y, heat t x y = 1 := by
  unfold heat
  have hint : Integrable (fun y : Fin d → ℝ => ∏ i, heat1 t (x i - y i))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun i u => heat1 t (x i - u))
      fun i => integrable_heat1_sub_left ht (x i)
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => heat1_nonneg _ _),
    integral_fintype_prod_eq_prod (fun i u => heat1 t (x i - u))]
  simp [integral_heat1_sub_left ht]

lemma heat_chapman_kolmogorov {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Fin d → ℝ) :
    ∫⁻ z, heat s x z * heat t z y = heat (s + t) x y := by
  unfold heat
  have e : ∀ z : Fin d → ℝ, ENNReal.ofReal (∏ i, heat1 s (x i - z i))
        * ENNReal.ofReal (∏ i, heat1 t (z i - y i))
      = ENNReal.ofReal (∏ i, heat1 s (x i - z i) * heat1 t (z i - y i)) := by
    intro z
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => heat1_nonneg _ _),
      Finset.prod_mul_distrib]
  simp_rw [e]
  have hint : Integrable (fun z : Fin d → ℝ => ∏ i, heat1 s (x i - z i) * heat1 t (z i - y i))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun i u => heat1 s (x i - u) * heat1 t (u - y i))
      fun i => integrable_heat1_mul_heat1 hs ht (x i) (y i)
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z => Finset.prod_nonneg fun i _ =>
        mul_nonneg (heat1_nonneg _ _) (heat1_nonneg _ _)),
    integral_fintype_prod_eq_prod (fun i u => heat1 s (x i - u) * heat1 t (u - y i))]
  simp_rw [integral_heat1_mul_heat1 hs ht]

/-- The heat kernel is a transition density with respect to the Lebesgue measure. -/
theorem isTransitionDensity_heat :
    IsTransitionDensity (heat (d := d)) (volume : Measure (Fin d → ℝ)) where
  measurable := measurable_heat
  lintegral_eq_one _ x ht := heat_lintegral_eq_one ht x
  chapman_kolmogorov _ _ x y hs ht := heat_chapman_kolmogorov hs ht x y

/-- The constant `1` is propagated by the heat kernel. -/
theorem isHarmonic_one (t₀ : ℝ) :
    IsHarmonic (heat (d := d)) (volume : Measure (Fin d → ℝ)) t₀ fun _ => 1 where
  measurable := measurable_const
  lintegral_eq s r x _ hsr := by
    simp only [mul_one]
    exact heat_lintegral_eq_one (sub_pos.mpr hsr) x

end StablePAM

#print axioms StablePAM.isTransitionDensity_heat
