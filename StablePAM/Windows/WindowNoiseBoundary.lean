import StablePAM.Noise.WindowStableIntegral
import StablePAM.Comparison.ComparisonTime

/-! The same-noise boundary uses the Lᵅ norm of the *difference* of the window amplitudes. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

/-- Linearity for two deterministic spatial integrands sharing exactly the same atom measure. -/
theorem ae_detMarkIntegral_sub (hN : SatisfiesMecke N P (intensity d α)) {g h : SpaceTime d → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hg : Measurable g) (hh : Measurable h)
    (hgi : Integrable (markAmplitude g I) (intensity d α)) (hhi : Integrable (markAmplitude h I) (intensity d α)) :
    ∀ᵐ ω ∂P, detMarkIntegral α g I (N ω)-detMarkIntegral α h I (N ω) = detMarkIntegral α (fun q => g q-h q) I (N ω) := by
  filter_upwards [ae_integrable_deterministic hN (measurable_markAmplitude hg hI) hgi,
    ae_integrable_deterministic hN (measurable_markAmplitude hh hI) hhi] with ω hωg hωh
  rw [detMarkIntegral,detMarkIntegral,← compInt_sub (G₁ := fun w _ => markAmplitude g I w)
    (G₂ := fun w _ => markAmplitude h I w) hωg hωh hgi hhi]
  simp only [detMarkIntegral,markAmplitude,sub_mul]

namespace SectionFour
open WindowFubini

/-- Integrated boundary layer for the two normalized kernels. It holds at every radius.
The bound is O(R⁻¹) before taking the αth root. -/
theorem window_kernel_difference_alpha (hd : 1 ≤ d) {α R t : ℝ} (ha : 1 ≤ α) (hR : 0 < R) (ht : 0 < t) :
    (∫⁻ q, ENNReal.ofReal (|heatStableAmplitude d α R t q-sharpStableAmplitude d α R t q|^α)) ≤
      ENNReal.ofReal (((2:ℝ)^d*d*Real.sqrt (2/Real.pi))*t*Real.sqrt t/R) := by
  let Q := Icc (fun _ : Fin d => -R) (fun _ => R)
  let k := R^(-(d:ℝ)/α)
  let C := (2:ℝ)^d*d*Real.sqrt (2/Real.pi)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hα := zero_lt_one.trans_le ha
  have hkpow : k^α = (R^d)⁻¹ := by
    rw [show k^α = (R^(-(d:ℝ)/α))^α from rfl,← Real.rpow_mul hR.le,div_mul_cancel₀ _ hα.ne',
      Real.rpow_neg hR.le,Real.rpow_natCast]
  let H := heatStableAmplitude d α R t
  let B := sharpStableAmplitude d α R t
  have hm : Measurable fun q => ENNReal.ofReal (|H q-B q|^α) := ((continuous_abs.measurable.comp
    ((measurable_heatStableAmplitude (d := d) (α := α) (R := R) (t := t)).sub measurable_sharpStableAmplitude)).pow_const α).ennreal_ofReal
  let D := C*Real.sqrt t/R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsp (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|H (s,y)-B (s,y)|^α)) ≤ ENNReal.ofReal D := by
    let φ := fun y => (phi (boxMeasure d R) t s y).toReal
    let χ := Q.indicator (fun _ => (1:ℝ))
    have hb (y : Fin d → ℝ) : B (s,y) = k*χ y := by
      by_cases hy : y ∈ Q <;> simp [B,sharpStableAmplitude,k,χ,Q,mem_prod,hs,hy,show 0 < s from hs.1,show s < t from hs.2] at *
    have hh (y : Fin d → ℝ) : H (s,y) = k*φ y := by
      simp only [H,heatStableAmplitude,ite_eq_left hs,comparisonKappa,ENNReal.toReal_mul,ENNReal.toReal_ofReal hk,k,φ]
    have hpoint (y : Fin d → ℝ) : ENNReal.ofReal (|H (s,y)-B (s,y)|^α) ≤
        ENNReal.ofReal (k^α)*ENNReal.ofReal |φ y-χ y| := by
      have hp : φ y ≤ 1 := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (phi_box_le_one R hs.2 y)
      have hp0 : 0 ≤ φ y := ENNReal.toReal_nonneg
      have hdif : |φ y-χ y| ≤ 1 := by
        by_cases hy : y ∈ Q
        · rw [show χ y = 1 from indicator_of_mem hy _]; exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [show χ y = 0 from indicator_of_notMem hy _,sub_zero,abs_of_nonneg hp0]; exact hp
      rw [hh,hb,← mul_sub,abs_mul,abs_of_nonneg hk,Real.mul_rpow hk (abs_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg hk _)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one (abs_nonneg _) hdif ha))
    have hl : (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|H (s,y)-B (s,y)|^α)) ≤
        ENNReal.ofReal (k^α)*ENNReal.ofReal (C*R^(d-1)*Real.sqrt (t-s)) := (lintegral_mono hpoint).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (heat_layer (d := d) R hR hs.2))
    apply hl.trans
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk _),hkpow]
    apply ENNReal.ofReal_le_ofReal
    have hpow : R^(d-1)*R = R^d := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp [pow_succ]
    dsimp only [D]
    change (R^d)⁻¹*(C*R^(d-1)*Real.sqrt (t-s)) ≤ C*Real.sqrt t/R
    rw [inv_mul_eq_div,div_le_div_iff₀ (pow_pos hR _) hR]
    calc
      _ = C*Real.sqrt (t-s)*R^d := by rw [← hpow]; ring
      _ ≤ _ := by gcongr; linarith [hs.1]
  change (∫⁻ q, ENNReal.ofReal (|H q-B q|^α) ∂((volume : Measure ℝ).prod volume)) ≤ _
  rw [lintegral_prod _ hm.aemeasurable]
  apply (lintegral_mono (g := (Ioo 0 t).indicator fun _ => ENNReal.ofReal D) ?_).trans_eq
  · rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,sub_zero,← ENNReal.ofReal_mul hD]
    congr 1; dsimp [D,C]; ring
  · intro s
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]; exact hsp s hs
    · have hn : ¬(0 < s ∧ s < t) := hs
      have hzero (y : Fin d → ℝ) : B (s,y) = 0 := by
        unfold B sharpStableAmplitude
        exact indicator_of_notMem (show (s,y) ∉ (Ioo 0 t) ×ˢ Q from fun h => hs h.1) _
      simp only [H,heatStableAmplitude,ite_eq_right hs,hzero,sub_zero,abs_zero,Real.zero_rpow hα.ne',
        ENNReal.ofReal_zero,lintegral_zero,indicator_of_notMem hs,le_rfl]

end SectionFour
end StablePAM
