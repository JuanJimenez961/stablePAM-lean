import StablePAM.Solution.CompensatedExt

/-! Finite-support approximation for the compensated second moment of bounded integrands. -/
open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology
namespace StablePAM

theorem lintegral_compInt_sq_le_of_sigmaFinite {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ] (hM : MeckeOn univ N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G)) {M : ℝ}
    (hb : ∀ p m, |G p m| ≤ M) (hM0 : 0 ≤ M) (hpred : IsPredictableFun G)
    (hint : (∫⁻ ω, (∫⁻ p, ‖G p (N ω)‖ₑ ∂μ) ∂P) ≠ ∞) :
    (∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ (2:ℕ) ∂P) ≤ ∫⁻ ω, (∫⁻ p, ‖G p (N ω)‖ₑ ^ (2:ℕ) ∂μ) ∂P := by
  let E := spanningSets μ
  let H := fun k (p : Atom X) m => (E k).indicator (fun p => G p m) p
  have hs (k : ℕ) : MeasurableSet (E k) := measurableSet_spanningSets μ k
  have hm (k : ℕ) : Measurable (uncurry (H k)) := by
    have e : uncurry (H k) = {u : Atom X × Measure (Atom X) | u.1 ∈ E k}.indicator (uncurry G) := by
      funext u; by_cases hu : u.1 ∈ E k <;> simp [H,uncurry,hu]
    rw [e]
    exact hG.indicator ((hs k).preimage measurable_fst)
  have hp (k : ℕ) : IsPredictableFun (H k) := by
    intro p x m ht
    by_cases h : p ∈ E k <;> simp [H,h,hpred p x m ht]
  have he (r : ℝ) : ENNReal.ofReal (r^2) = ‖r‖ₑ ^ (2:ℕ) := by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have hB (k : ℕ) : (∫⁻ ω, ‖compInt (H k) μ (N ω)‖ₑ ^ (2:ℕ) ∂P) ≤ ∫⁻ ω, (∫⁻ p, ‖G p (N ω)‖ₑ ^ (2:ℕ) ∂μ) ∂P := by
    have b (p m) : |H k p m| ≤ M := by by_cases h : p ∈ E k <;> simp [H,h,hb p m,hM0]
    have e := lintegral_compInt_sq hM (hs k) (subset_univ _) (measure_spanningSets_lt_top μ k).ne (hm k) b
      (fun p m h => indicator_of_notMem h _) (hp k)
    simp only [he] at e
    rw [e]
    apply lintegral_mono fun ω => lintegral_mono fun p => ?_
    by_cases h : p ∈ E k <;> simp [H,h]
  have ha : ∀ᵐ ω ∂P, ‖compInt G μ (N ω)‖ₑ ^ (2:ℕ) = liminf (fun k => ‖compInt (H k) μ (N ω)‖ₑ ^ (2:ℕ)) atTop := by
    filter_upwards [ae_integrable_of_mecke hM hG (by simp) hpred hint] with ω hω
    have h : Tendsto (fun k => compInt (H k) μ (N ω)) atTop (𝓝 (compInt G μ (N ω))) :=
      tendsto_compInt_indicator hs (monotone_spanningSets μ) (iUnion_spanningSets μ) hω.1 hω.2
    have e := ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto _).comp ((continuous_eNorm.tendsto _).comp h)
    simpa only [Function.comp_def,ENNReal.rpow_two] using e.liminf_eq.symm
  rw [lintegral_congr_ae ha]
  exact (lintegral_liminf_le (fun k => (measurable_compInt_kernel N (hm k)).eNorm.pow_const 2)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hB))

lemma lintegral_le_sqrt_lintegral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂P) ≤ (∫⁻ ω, f ω ^ (2:ℕ) ∂P)^(1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf.aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
  simpa only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.rpow_two,one_pow] using h

end StablePAM
