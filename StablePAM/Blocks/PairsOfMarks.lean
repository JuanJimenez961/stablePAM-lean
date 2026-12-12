module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The deterministic double integral in Lemma 5.10 (pairs of marks).
Interval integrals use Lebesgue measure, so single endpoints have zero mass. -/

@[expose] public section

open MeasureTheory Set Real

namespace StablePAM

/-- The manuscript's double integral, with both marks in [A^(1/4), A^(3/4)]. -/
noncomputable def pairMarkIntegral (α A σ : ℝ) : ℝ :=
  let l := A ^ (1 / 4 : ℝ)
  let h := A ^ (3 / 4 : ℝ)
  ∫ x in l..h, ∫ y in l..h, if σ * A < x * y then (x * y) ^ (-1 - α) else 0

private theorem power_integral {α l h : ℝ} (hα : 0 < α) (hl : 0 < l) (hh : 0 < h) :
    ∫ y in l..h, y ^ (-1 - α) = (l ^ (-α) - h ^ (-α)) / α := by
  rw [integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hl hh⟩),
    show -1 - α + 1 = -α by ring]
  ring

/-- Integrand after integrating out the second mark. The lower endpoint of its
admissible interval is the threshold k/x clipped to the original interval. -/
private noncomputable def slice (α l h k x : ℝ) : ℝ :=
  x ^ (-1 - α) * (((max l (min (k / x) h)) ^ (-α) - h ^ (-α)) / α)

private theorem inner_eq_slice {α l h k x : ℝ} (hα : 0 < α) (hl : 0 < l)
    (hlh : l ≤ h) (hx : 0 < x) :
    (∫ y in l..h, if k < x * y then (x * y) ^ (-1 - α) else 0) = slice α l h k x := by
  let m := max l (min (k / x) h)
  have hlm : l ≤ m := le_max_left _ _
  have hmh : m ≤ h := max_le hlh (min_le_right _ _)
  have heq : Ioi (k / x) ∩ Ioc l h = Ioc m h := by
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, m, max_lt_iff, min_lt_iff]
    grind
  have hf : (fun y : ℝ => if k < x * y then (x * y) ^ (-1 - α) else 0) =
      (Ioi (k / x)).indicator (fun y => (x * y) ^ (-1 - α)) := by
    ext y
    simp only [indicator, mem_Ioi, div_lt_iff₀ hx, mul_comm y x]
  rw [intervalIntegral.integral_of_le hlh, hf, MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, heq, ← intervalIntegral.integral_of_le hmh]
  calc
    _ = ∫ y in m..h, x ^ (-1 - α) * y ^ (-1 - α) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hmh] at hy
      exact Real.mul_rpow hx.le ((hl.le.trans hlm).trans hy.1)
    _ = _ := by rw [intervalIntegral.integral_const_mul, power_integral hα (hl.trans_le hlm)
                          (hl.trans_le hlh)]; rfl

private theorem slice_integrable {α l h k a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (slice α l h k) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hxpos := (lt_min ha hb).trans_le hx.1
  have hm : 0 < max l (min (k / x) h) := hl.trans_le (le_max_left _ _)
  unfold slice
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | exact hxpos.ne' | exact Or.inl hxpos.ne' | exact Or.inl hm.ne' | assumption)

private theorem slice_nonneg {α l h k x : ℝ} (hα : 0 < α) (hl : 0 < l)
    (hlh : l ≤ h) (hx : 0 < x) : 0 ≤ slice α l h k x := by
  apply mul_nonneg (Real.rpow_nonneg hx.le _)
  apply div_nonneg _ hα.le
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (hl.trans_le (le_max_left _ _))
    (max_le hlh (min_le_right _ _)) (by linarith))

private theorem pair_eq_slices {α A : ℝ} (hα : 0 < α) (hA : 1 < A) (σ : ℝ) :
    pairMarkIntegral α A σ = ∫ x in A ^ (1/4 : ℝ)..A ^ (3/4 : ℝ),
      slice α (A ^ (1/4 : ℝ)) (A ^ (3/4 : ℝ)) (σ * A) x := by
  have hpos := zero_lt_one.trans hA
  have hlh := Real.rpow_le_rpow_of_exponent_le hA.le (by norm_num : (1/4 : ℝ) ≤ 3/4)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hlh] at hx
  exact inner_eq_slice hα (Real.rpow_pos_of_pos hpos _) hlh ((Real.rpow_pos_of_pos hpos _).trans_le hx.1)

/-- Lemma 5.10, monotonicity in the product threshold. -/
theorem pairMarkIntegral_antitone {α A : ℝ} (hα : 0 < α) (hA : 1 < A) :
    Antitone (pairMarkIntegral α A) := by
  intro s t hst
  rw [pair_eq_slices hα hA, pair_eq_slices hα hA]
  have hpos := zero_lt_one.trans hA
  have hl := Real.rpow_pos_of_pos hpos (1/4 : ℝ)
  have hh := Real.rpow_pos_of_pos hpos (3/4 : ℝ)
  apply intervalIntegral.integral_mono_on (Real.rpow_le_rpow_of_exponent_le hA.le (by norm_num))
    (slice_integrable hl hl hh) (slice_integrable hl hl hh)
  intro x hx
  have hxpos := hl.trans_le hx.1
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hxpos.le _)
  apply div_le_div_of_nonneg_right _ hα.le
  apply sub_le_sub_right
  apply Real.rpow_le_rpow_of_nonpos (hl.trans_le (le_max_left _ _)) _ (neg_nonpos.mpr hα.le)
  exact max_le_max_left _ (min_le_min_right _
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hpos.le) hxpos.le))

private theorem density_cancel {α k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    x ^ (-1 - α) * (k / x) ^ (-α) = k ^ (-α) * x⁻¹ := by
  rw [show -1 - α = -α - 1 by ring, Real.rpow_sub_one hx.ne', Real.div_rpow hk.le hx.le]
  field_simp [(Real.rpow_pos_of_pos hx (-α)).ne']

private theorem slice_upper {α l h k x : ℝ} (hα : 0 < α) (hl : 0 < l) (hlh : l ≤ h)
    (hk : 0 < k) (hx : 0 < x) :
    slice α l h k x ≤ (k ^ (-α) / α) * x⁻¹ := by
  by_cases hr : k / x ≤ h
  · unfold slice
    rw [min_eq_left hr, show k ^ (-α) / α * x⁻¹ = x ^ (-1 - α) * ((k / x) ^ (-α) / α) by
      rw [← mul_div_assoc, density_cancel hk hx]; ring]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
    apply div_le_div_of_nonneg_right _ hα.le
    exact (sub_le_self _ (Real.rpow_nonneg (hl.le.trans hlh) _)).trans
      (Real.rpow_le_rpow_of_nonpos (div_pos hk hx) (le_max_right _ _) (neg_nonpos.mpr hα.le))
  · simp only [slice, min_eq_right (le_of_not_ge hr), max_eq_right hlh, sub_self, zero_div, mul_zero]
    positivity

private theorem inv_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
  (continuousOn_inv₀.mono (show uIcc a b ⊆ {0}ᶜ from
    fun _ hx => ((lt_min ha hb).trans_le hx.1).ne')).intervalIntegrable

/-- Lemma 5.10, upper bound for every positive threshold. -/
theorem pairMarkIntegral_upper {α A σ : ℝ} (hα : 0 < α) (hA : 1 < A) (hσ : 0 < σ) :
    pairMarkIntegral α A σ ≤ 1 / (2 * α) * σ ^ (-α) * A ^ (-α) * log A := by
  let l := A ^ (1/4 : ℝ)
  let h := A ^ (3/4 : ℝ)
  have hpos := zero_lt_one.trans hA
  have hl : 0 < l := Real.rpow_pos_of_pos hpos _
  have hh : 0 < h := Real.rpow_pos_of_pos hpos _
  have hlh : l ≤ h := Real.rpow_le_rpow_of_exponent_le hA.le (by norm_num)
  rw [pair_eq_slices hα hA]
  calc
    _ ≤ ∫ x in l..h, ((σ * A) ^ (-α) / α) * x⁻¹ :=
      intervalIntegral.integral_mono_on hlh (slice_integrable hl hl hh)
        ((inv_integrable hl hh).const_mul _) fun _ hx =>
          slice_upper hα hl hlh (mul_pos hσ hpos) (hl.trans_le hx.1)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hl hh,
        Real.log_div hh.ne' hl.ne', Real.mul_rpow hσ.le hpos.le]
      dsimp [h, l]
      rw [Real.log_rpow hpos, Real.log_rpow hpos]
      ring

/-- On the subinterval where the threshold lies between the two cutoffs,
the cross-section integrates to a logarithm minus a power correction. -/
private theorem lower_on_band {α l h k a : ℝ} (hα : 0 < α) (hl : 0 < l)
    (hla : l ≤ a) (hah : a ≤ h) (hlk : l * h ≤ k) (hak : a * h = k) :
    k ^ (-α) / α * log (h / a) - (h ^ (-α) / α) * (a ^ (-α) / α) ≤
      ∫ x in l..h, slice α l h k x := by
  have ha := hl.trans_le hla
  have hh := ha.trans_le hah
  have hk : 0 < k := hak ▸ mul_pos ha hh
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ (-1 - α)) volume a h :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (notMem_uIcc_of_lt ha hh))
  have hband : (∫ x in a..h, slice α l h k x) =
      k ^ (-α) / α * log (h / a) -
        (h ^ (-α) / α) * ((a ^ (-α) - h ^ (-α)) / α) := by
    calc
      _ = ∫ x in a..h, (k ^ (-α) / α * x⁻¹ - h ^ (-α) / α * x ^ (-1 - α)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hah] at hx
        have hxpos := ha.trans_le hx.1
        have hlo : l ≤ k / x := (le_div_iff₀ hxpos).mpr
          ((mul_le_mul_of_nonneg_left hx.2 hl.le).trans hlk)
        have hhi : k / x ≤ h := (div_le_iff₀ hxpos).mpr (by
          rw [← hak, mul_comm h x]
          exact mul_le_mul_of_nonneg_right hx.1 hh.le)
        change slice α l h k x = _
        unfold slice
        rw [min_eq_left hhi, max_eq_right hlo]
        dsimp
        linear_combination (1 / α) * density_cancel (α := α) hk hxpos
      _ = _ := by
        rw [intervalIntegral.integral_sub ((inv_integrable ha hh).const_mul _) (hpow.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_inv_of_pos ha hh, power_integral hα ha hh]
  calc
    _ ≤ ∫ x in a..h, slice α l h k x := by
      rw [hband]
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.rpow_nonneg hh.le _) hα.le)
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hh.le _)) hα.le
    _ ≤ _ := intervalIntegral.integral_mono_interval hla hah le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
        slice_nonneg hα hl (hla.trans hah) (hl.trans hx.1))) (slice_integrable hl hl hh)

/-- Lemma 5.10, lower bound on 1 ≤ σ ≤ A^(1/2), including both endpoints. -/
theorem pairMarkIntegral_lower {α A σ : ℝ} (hα : 0 < α) (hA : 1 < A)
    (hσ : 1 ≤ σ) (hσA : σ ≤ A ^ (1/2 : ℝ)) :
    1 / α * σ ^ (-α) * A ^ (-α) * (1/2 * log A - log σ - 1/α) ≤
      pairMarkIntegral α A σ := by
  let l := A ^ (1/4 : ℝ)
  let h := A ^ (3/4 : ℝ)
  have hpos := zero_lt_one.trans hA
  have hs := zero_lt_one.trans_le hσ
  have hl : 0 < l := Real.rpow_pos_of_pos hpos _
  have hh : 0 < h := Real.rpow_pos_of_pos hpos _
  have hlh : l * h = A := by
    dsimp [l, h]
    rw [← Real.rpow_add hpos]
    norm_num
  have hlow : l ≤ σ * l := le_mul_of_one_le_left hl.le hσ
  have hhigh : σ * l ≤ h := by
    calc
      _ ≤ A ^ (1/2 : ℝ) * l := mul_le_mul_of_nonneg_right hσA hl.le
      _ = h := by unfold l h; rw [← Real.rpow_add hpos]; norm_num
  have hprod : σ * l * h = σ * A := by rw [mul_assoc, hlh]
  have hlog : log (h / (σ * l)) = 1/2 * log A - log σ := by
    rw [Real.log_div hh.ne' (mul_pos hs hl).ne', Real.log_mul hs.ne' hl.ne']
    unfold h l
    rw [Real.log_rpow hpos, Real.log_rpow hpos]
    ring
  have hpow : h ^ (-α) * (σ * l) ^ (-α) = (σ * A) ^ (-α) := by
    rw [mul_comm, ← Real.mul_rpow (mul_pos hs hl).le hh.le, hprod]
  rw [pair_eq_slices hα hA]
  apply le_trans _ (lower_on_band hα hl hlow hhigh (hlh.le.trans (le_mul_of_one_le_left hpos.le hσ)) hprod)
  rw [hlog, show h ^ (-α) / α * ((σ * l) ^ (-α) / α) =
    (σ * A) ^ (-α) / α ^ 2 by rw [← hpow]; ring, Real.mul_rpow hs.le hpos.le]
  exact le_of_eq (by ring)

end StablePAM
