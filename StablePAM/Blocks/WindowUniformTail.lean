import StablePAM.Main.WindowWeakConvergence

/-! Uniform integrability of the cutoff approximations and control of the tails of the full averages. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology NNReal
namespace StablePAM.SectionFour

def absoluteExcess (K x : ℝ) : ℝ := max (|x|-K) 0

theorem absoluteExcess_lipschitz (K : ℝ) : LipschitzWith 1 (absoluteExcess K) := by
  apply LipschitzWith.max_const (a := 0)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

theorem absoluteExcess_le_power {q K : ℝ} (hq : 1<q) (hK : 0<K) (x : ℝ) :
    absoluteExcess K x ≤ K^(1-q) * |x|^q := by
  unfold absoluteExcess
  apply max_le _ (by positivity)
  rcases le_total |x| K with H|H
  · exact (sub_nonpos.mpr H).trans (by positivity)
  · have hp : 0 < |x| := hK.trans_le H
    have hh := Real.rpow_le_rpow hK.le H (sub_nonneg.mpr hq.le)
    rw [show 1-q= -(q-1) by ring,Real.rpow_neg hK.le,← div_eq_inv_mul]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hK _)).mpr
    have ht : |x| * |x|^(q-1) = |x|^q := by
      rw [mul_comm,← Real.rpow_add_one hp.ne',sub_add_cancel]
    exact ((mul_le_mul_of_nonneg_right (sub_le_self _ hK.le) (Real.rpow_nonneg hK.le _)).trans
      (mul_le_mul_of_nonneg_left hh hp.le)).trans_eq ht

theorem integral_absoluteExcess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {q K C : ℝ} (hq : 1<q) (hK : 0<K) (hC : 0≤C)
    (h : eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal C) :
    (∫ ω, absoluteExcess K (X ω) ∂P) ≤ K^(1-q)*C^q := by
  have hq0 := zero_lt_one.trans hq
  let r : ℝ≥0 := ⟨q,hq0.le⟩
  have hr : r ≠ 0 := ne_of_gt (show 0<r from hq0)
  have hqI : (∫⁻ ω, ‖X ω‖ₑ^q ∂P) ≤ ENNReal.ofReal (C^q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hC hq0.le,show q=(r:ℝ) from rfl,← eLpNorm_nnreal_pow_eq_lintegral hr hX.aestronglyMeasurable]
    apply ENNReal.rpow_le_rpow _ hq0.le
    have hr₁ : (r:ℝ≥0∞) = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [hr₁]; exact h
  have h₀ : 0≤K^(1-q) := Real.rpow_nonneg hK.le _
  have hm := ((absoluteExcess_lipschitz K).continuous.measurable.comp hX)
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => absoluteExcess K (X ω)) (ae_of_all _ fun _ => le_max_right _ _) hm.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg h₀ (Real.rpow_nonneg hC _))
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (K^(1-q))*‖X ω‖ₑ^q ∂P := by
      apply lintegral_mono; intro ω
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,← ENNReal.ofReal_mul h₀]
      exact ENNReal.ofReal_le_ofReal (absoluteExcess_le_power hq hK _)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul h₀]
      exact mul_le_mul' le_rfl hqI

/-- An explicit tail bound for the full averages. Sending a to zero first costs only the
large-mark error of order 1/R; taking R to infinity and then K to infinity gives uniform integrability. -/
theorem fullWindowLaw_absoluteExcess_bounded {Λ : ℝ} {d : ℕ} {α p q t : ℝ} (hα : 1<α) (hp : α<p) (hp2 : p<2)
    (hpd : (d:ℝ)*(p-1)/2<1) (hq : 1<q) (hqa : q<α) (ht : 0<t) (hΛ : 0≤Λ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R K : ℝ}, 0<β → β≤1 → 1≤R → 0<K → comparisonRate α β R≤Λ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      (∫ x, absoluteExcess K x ∂fullWindowLaw N P α β R t) ≤ K^(1-q)*C^q + ((2:ℝ)^(d+1)*α*t/(α-1))*R⁻¹ := by
  have hda : (d:ℝ)*(α-1)/2<1 := by nlinarith only [hpd,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hp.le)]
  obtain ⟨C,hC,H⟩ := compensatedM_comparisonCutoff_uniform_Lq hα (hp.trans hp2) hda ht hq hqa hΛ
  refine ⟨C,hC,?_⟩
  intro β R K hβ hβ1 hR hK hbudget Ω _ P _ N _ hN
  let b := comparisonCutoff d α R
  have hb : 1≤b := comparisonCutoff_ge_one hα hR
  have hr := zero_lt_one.trans_le hR
  apply le_of_cutoff_errors (C := 0) (R := R) hN hα (hp.trans hp2) hda hβ.le ht.le hp
  intro a ha ha1
  have hv := H hβ hβ1 hR ha ha1 hbudget ht.le le_rfl hN
  have H₁ := integral_absoluteExcess_le (measurable_compensatedM (N := N)) hq hK hC hv
  have H₂ := (abs_le.mp (cutoff_expectation_removal hN hα (hp.trans hp2) hda hβ hr ht.le ha (ha1.trans hb)
    (absoluteExcess_lipschitz K))).2
  rw [comparisonCutoff_tail hα hr] at H₂
  linarith only [H₁,H₂]

/-- Unit mark budget after calibration of the spatial cutoff. -/
theorem fullWindowLaw_absoluteExcess {d : ℕ} {α p q t : ℝ} (hα : 1<α) (hp : α<p) (hp2 : p<2)
    (hpd : (d:ℝ)*(p-1)/2<1) (hq : 1<q) (hqa : q<α) (ht : 0<t) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R K : ℝ}, 0<β → β≤1 → 1≤R → 0<K → comparisonRate α β R≤comparisonBudget d α →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      (∫ x, absoluteExcess K x ∂fullWindowLaw N P α β R t) ≤ K^(1-q)*C^q + ((2:ℝ)^(d+1)*α*t/(α-1))*R⁻¹ :=
  fullWindowLaw_absoluteExcess_bounded hα hp hp2 hpd hq hqa ht (comparisonBudget_pos hα).le

end StablePAM.SectionFour
