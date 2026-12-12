/-
Truncation of the large marks at a level growing in space, and conditioning on the event that
no atom is truncated.  These are the first two steps towards removing the hypothesis on `Ψ`
in `Mild.tendstoInMeasure_mild`.

* `satisfiesMecke_withDensity_void`: under `1_{N(R) = 0} dP` the random measure `N` satisfies
  the Mecke equation with intensity `μ|_{Rᶜ}`.  The density does not change when an atom
  outside `R` is added, and vanishes when an atom of `R` is added.
* `levyMeasure_Ioi`: `ν_α((c,∞)) = c^{−α}`.
* `truncSet t x₀ γ L = {(s,y,z) : 0 < s < t, z > L (1 + ‖y − x₀‖)^γ}`: for `γ α > d` its
  intensity is finite (`intensity_truncSet_ne_top`) and tends to `0` as `L → ∞`
  (`tendsto_intensity_truncSet`), so `P(N(truncSet) ≠ 0) → 0` (`tendsto_prob_truncSet`).
-/
import StablePAM.Solution.Mild
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

section Void

variable {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]
  {N : Kernel Ω S} [IsSFiniteKernel N] {P : Measure Ω} {μ : Measure S}

/-- `1_{m(R) = 0}`. -/
noncomputable def voidInd (R : Set S) (m : Measure S) : ℝ≥0∞ := if m R = 0 then 1 else 0

lemma voidInd_add_dirac {R : Set S} (hR : MeasurableSet R) (m : Measure S) (p : S) :
    voidInd R (m + Measure.dirac p) = voidInd R m * Rᶜ.indicator 1 p := by
  unfold voidInd
  rw [add_apply, Measure.dirac_apply' _ hR]
  by_cases hp : p ∈ R
  · rw [indicator_of_mem hp, indicator_of_notMem (show p ∉ Rᶜ from fun h => h hp)]
    simp
  · rw [indicator_of_notMem hp, indicator_of_mem (show p ∈ Rᶜ from hp)]
    simp

/-- **Conditioning on a void region.**  Under `1_{N(R)=0} dP`, `N` satisfies the Mecke
equation with intensity `μ|_{Rᶜ}`. -/
theorem satisfiesMecke_withDensity_void [SFinite P] (hM : SatisfiesMecke N P μ) {R : Set S}
    (hR : MeasurableSet R) :
    SatisfiesMecke N (P.withDensity fun ω => voidInd R (N ω)) (μ.restrict Rᶜ) := by
  have hH : Measurable fun ω => voidInd R (N ω) := by
    unfold voidInd
    exact Measurable.ite ((N.measurable_coe hR) (measurableSet_singleton 0)) measurable_const
      measurable_const
  refine ⟨fun F hF1 hF2 => ?_⟩
  have hin : Measurable fun ω => ∫⁻ p, F p (N ω) ∂(N ω) := by
    have h0 := hF1.comp (measurable_swap : Measurable fun v : Ω × S => (v.2, v.1))
    exact Measurable.lintegral_kernel_prod_right' (κ := N) (f := fun v : Ω × S => F v.2 (N v.1)) h0
  rw [lintegral_withDensity_eq_lintegral_mul _ hH hin]
  have e1 : ∀ ω, ((fun ω => voidInd R (N ω)) * fun ω => ∫⁻ p, F p (N ω) ∂(N ω)) ω
      = ∫⁻ p, voidInd R (N ω) * F p (N ω) ∂(N ω) := by
    intro ω
    have hm : Measurable fun p : S => F p (N ω) :=
      hF1.comp (measurable_id.prodMk measurable_const)
    simp only [Pi.mul_apply]
    rw [lintegral_const_mul _ hm]
  simp_rw [e1]
  have hG1 : Measurable fun u : S × Ω => voidInd R (N u.2) * F u.1 (N u.2) :=
    (hH.comp measurable_snd).mul hF1
  have hG2 : Measurable fun u : S × Ω =>
      voidInd R (N u.2 + Measure.dirac u.1) * F u.1 (N u.2 + Measure.dirac u.1) := by
    have e : (fun u : S × Ω => voidInd R (N u.2 + Measure.dirac u.1)
        * F u.1 (N u.2 + Measure.dirac u.1))
        = fun u => (voidInd R (N u.2) * Rᶜ.indicator 1 u.1) * F u.1 (N u.2 + Measure.dirac u.1) :=
      funext fun u => by rw [voidInd_add_dirac hR]
    rw [e]
    exact ((hH.comp measurable_snd).mul ((measurable_one.indicator hR.compl).comp
      measurable_fst)).mul hF2
  rw [hM.mecke (fun p m => voidInd R m * F p m) hG1 hG2]
  simp_rw [voidInd_add_dirac hR]
  rw [← lintegral_indicator hR.compl]
  refine lintegral_congr fun p => ?_
  have hm : Measurable fun ω => F p (N ω + Measure.dirac p) :=
    hF2.comp (measurable_const.prodMk measurable_id)
  by_cases hp : p ∈ Rᶜ
  · simp only [indicator_of_mem hp, Pi.one_apply, mul_one]
    rw [lintegral_withDensity_eq_lintegral_mul _ hH hm]
    rfl
  · rw [indicator_of_notMem hp]
    simp [indicator_of_notMem hp]

end Void

/-! ### The Lévy measure of a half-line -/

lemma levyMeasure_Ioi {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    levyMeasure α (Ioi c) = ENNReal.ofReal (c ^ (-α)) := by
  unfold levyMeasure
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hc.le)]
  have hint : IntegrableOn (fun z : ℝ => α * z ^ (-1 - α)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul α
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz =>
      mul_nonneg hα.le (Real.rpow_nonneg (hc.trans hz).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc]
  congr 1
  have h1 : -1 - α + 1 = -α := by ring
  rw [h1]
  field_simp

/-! ### The truncation set -/

variable {d : ℕ}

/-- The atoms `(s,y,z)` with `0 < s < t` and `z > L (1 + ‖y − x₀‖)^γ`. -/
def truncSet (t : ℝ) (x₀ : Fin d → ℝ) (γ L : ℝ) : Set (Atom (Fin d → ℝ)) :=
  {p | p.1 ∈ Ioo 0 t ∧ L * (1 + ‖p.2.1 - x₀‖) ^ γ < p.2.2}

lemma measurableSet_truncSet (t : ℝ) (x₀ : Fin d → ℝ) (γ L : ℝ) :
    MeasurableSet (truncSet t x₀ γ L) := by
  have h1 : Measurable fun p : Atom (Fin d → ℝ) => p.1 := measurable_fst
  have h2 : Measurable fun p : Atom (Fin d → ℝ) => L * (1 + ‖p.2.1 - x₀‖) ^ γ := by fun_prop
  have h3 : Measurable fun p : Atom (Fin d → ℝ) => p.2.2 := by fun_prop
  exact (measurableSet_Ioo.preimage h1).inter (measurableSet_lt h2 h3)

/-- `μ(truncSet) = t⁺ ∫ (L (1 + ‖y − x₀‖)^γ)^{−α} dy` for `L > 0`. -/
lemma intensity_truncSet {α : ℝ} (hα : 0 < α) (t : ℝ) (x₀ : Fin d → ℝ)
    {γ L : ℝ} (hL : 0 < L) :
    intensity d α (truncSet t x₀ γ L)
      = ENNReal.ofReal t * ∫⁻ y, ENNReal.ofReal ((L * (1 + ‖y - x₀‖) ^ γ) ^ (-α)) := by
  unfold intensity
  rw [Measure.prod_apply (measurableSet_truncSet t x₀ γ L)]
  have e : ∀ s : ℝ, ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))
      (Prod.mk s ⁻¹' truncSet t x₀ γ L)
      = (Ioo 0 t).indicator (fun _ => ∫⁻ y, ENNReal.ofReal ((L * (1 + ‖y - x₀‖) ^ γ) ^ (-α))) s := by
    intro s
    have hms : MeasurableSet (Prod.mk s ⁻¹' truncSet t x₀ γ L) :=
      measurable_prodMk_left (measurableSet_truncSet t x₀ γ L)
    rw [Measure.prod_apply hms]
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]
      refine lintegral_congr fun y => ?_
      have hpos : 0 < L * (1 + ‖y - x₀‖) ^ γ :=
        mul_pos hL (Real.rpow_pos_of_pos (by positivity) _)
      rw [← levyMeasure_Ioi hα hpos]
      congr 1
      ext z
      simp [truncSet, hs.1, hs.2]
    · rw [indicator_of_notMem hs]
      simp only [mem_Ioo, not_and, not_lt] at hs
      have e0 : ∀ y, Prod.mk y ⁻¹' (Prod.mk s ⁻¹' truncSet t x₀ γ L) = ∅ := fun y => by
        ext z
        simp only [truncSet, mem_preimage, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false,
          iff_false, not_and]
        intro h1 _
        exact absurd (hs h1.1) (not_le.mpr h1.2)
      simp [e0]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
    mul_comm]

/-- For `γ α > d`: `∫ (1 + ‖y − x₀‖)^{−γα} dy < ∞`. -/
lemma lintegral_one_add_norm_ne_top {α γ : ℝ} (hγ : (d : ℝ) < γ * α) (x₀ : Fin d → ℝ) :
    ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((1 + ‖y - x₀‖) ^ (-(γ * α))) ≠ ∞ := by
  have hfin : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < γ * α := by
    rw [Module.finrank_fin_fun]
    exact hγ
  have hint := integrable_one_add_norm (E := Fin d → ℝ) (μ := volume) hfin
  have h := (hint.comp_sub_right x₀).lintegral_lt_top
  refine (lt_of_le_of_lt (le_of_eq ?_) h).ne
  rfl

lemma intensity_truncSet_eq {α : ℝ} (hα : 0 < α) (t : ℝ) (x₀ : Fin d → ℝ) {γ L : ℝ}
    (hL : 0 < L) :
    intensity d α (truncSet t x₀ γ L)
      = ENNReal.ofReal t * (ENNReal.ofReal (L ^ (-α))
        * ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((1 + ‖y - x₀‖) ^ (-(γ * α)))) := by
  rw [intensity_truncSet hα t x₀ hL]
  congr 1
  have hm : Measurable fun y : Fin d → ℝ => ENNReal.ofReal ((1 + ‖y - x₀‖) ^ (-(γ * α))) := by
    fun_prop
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun y => ?_
  have h1 : (0 : ℝ) ≤ 1 + ‖y - x₀‖ := by positivity
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
    Real.mul_rpow hL.le (Real.rpow_nonneg h1 _), ← Real.rpow_mul h1]
  congr 3
  ring

/-- **The truncation is negligible.**  For `γ α > d`: `P(N(truncSet t x₀ γ L) ≠ 0) → 0` as
`L → ∞`. -/
theorem tendsto_prob_truncSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} {α : ℝ}
    (hM : SatisfiesMecke N P (intensity d α)) (hα : 0 < α) (t : ℝ) (x₀ : Fin d → ℝ) {γ : ℝ}
    (hγ : (d : ℝ) < γ * α) :
    Tendsto (fun L : ℝ => P {ω | N ω (truncSet t x₀ γ L) ≠ 0}) atTop (𝓝 0) := by
  have hI := lintegral_one_add_norm_ne_top hγ x₀
  have hμ : Tendsto (fun L : ℝ => intensity d α (truncSet t x₀ γ L)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℝ => ENNReal.ofReal (L ^ (-α))) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_rpow_neg_atTop hα)
      rw [ENNReal.ofReal_zero] at h
      exact h
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr hI))
      (Or.inr ENNReal.ofReal_ne_top : (0 * _ : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal t ≠ ∞)
    simp only [zero_mul, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact (intensity_truncSet_eq hα t x₀ hL).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ
    (Eventually.of_forall fun L => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hR := measurableSet_truncSet t x₀ γ L
  have hfin : intensity d α (truncSet t x₀ γ L) ≠ ∞ := by
    rw [intensity_truncSet_eq hα t x₀ hL]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)
  calc P {ω | N ω (truncSet t x₀ γ L) ≠ 0}
      ≤ P {ω | 1 ≤ N ω (truncSet t x₀ γ L)} := by
        refine measure_mono_ae ?_
        filter_upwards [ae_count_nat hM hR hfin] with ω hω h0
        obtain ⟨n, hn⟩ := hω
        have h0' : N ω (truncSet t x₀ γ L) ≠ 0 := h0
        rw [hn] at h0' ⊢
        have : n ≠ 0 := fun h => h0' (by rw [h, Nat.cast_zero])
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    _ = 1 * P {ω | 1 ≤ N ω (truncSet t x₀ γ L)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, N ω (truncSet t x₀ γ L) ∂P :=
        mul_meas_ge_le_lintegral₀ (N.measurable_coe hR).aemeasurable 1
    _ = intensity d α (truncSet t x₀ γ L) := by
        rw [ProbabilityTheory.lintegral_count hM hR, measure_univ, mul_one]

end StablePAM
