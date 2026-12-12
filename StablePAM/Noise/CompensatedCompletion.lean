import StablePAM.Solution.CompensatedExt
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Completion of the compensated Poisson integral under a single moment hypothesis.
Both exponents use the same bounded finite-intensity approximations. -/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
namespace StablePAM.CompensatedCompletion

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (Atom X)} [SigmaFinite μ]

private abbrev Field (X : Type*) [MeasurableSpace X] := Atom X → Measure (Atom X) → ℝ

/-- Restrict to the nth finite-intensity set and discard values larger than n. -/
noncomputable def truncation (μ : Measure (Atom X)) [SigmaFinite μ] (G : Atom X → Measure (Atom X) → ℝ)
    (n : ℕ) (z : Atom X) (m : Measure (Atom X)) : ℝ := by
  classical
  exact if z ∈ spanningSets μ n ∧ |G z m| ≤ n then G z m else 0

private lemma trunc_meas {G : Field X} (hm : Measurable (uncurry G)) (n : ℕ) :
    Measurable (uncurry (truncation μ G n)) :=
  Measurable.ite (((measurableSet_spanningSets μ n).preimage measurable_fst).inter
    (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)) hm measurable_const

private lemma trunc_eventually (G : Field X) (z : Atom X) (m : Measure (Atom X)) :
    ∀ᶠ n in atTop, truncation μ G n z m = G z m := by
  obtain ⟨k,hk⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets μ) z
  obtain ⟨l,hl⟩ := exists_nat_ge |G z m|
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l] with n hn hnl
  have hz := monotone_spanningSets μ hn hk
  have hv : |G z m| ≤ n := hl.trans (by exact_mod_cast hnl)
  simp [truncation,hz,hv]

private structure Bounded (μ : Measure (Atom X)) (G : Field X) : Prop where
  meas : Measurable (uncurry G)
  pred : IsPredictableFun G
  bounds : ∃ (E : Set (Atom X)) (M : ℝ), MeasurableSet E ∧ μ E ≠ ∞ ∧
    (∀ z m, |G z m| ≤ M) ∧ ∀ z m, z ∉ E → G z m = 0

private lemma trunc_bounded {G : Field X} (hm : Measurable (uncurry G))
    (hp : IsPredictableFun G) (n : ℕ) : Bounded μ (truncation μ G n) := by
  refine ⟨trunc_meas hm n, ?_, spanningSets μ n, n, measurableSet_spanningSets μ n,
    (measure_spanningSets_lt_top μ n).ne, ?_, ?_⟩
  · intro z x m ht
    unfold truncation
    rw [hp z x m ht]
  · intro z m
    unfold truncation
    split <;> simp_all
  · intro z m hz
    simp [truncation,hz]

omit [SigmaFinite μ] in
private lemma Bounded.sub {G H : Field X} (g : Bounded μ G) (h : Bounded μ H) :
    Bounded μ (fun z m => G z m - H z m) := by
  obtain ⟨A,M,hA,hAf,hM,hs⟩ := g.bounds
  obtain ⟨B,L,hB,hBf,hL,ht⟩ := h.bounds
  refine ⟨g.meas.sub h.meas, fun z x m le => by rw [g.pred z x m le,h.pred z x m le],
    A ∪ B,M+L,hA.union hB, (measure_union_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hAf.lt_top,hBf.lt_top⟩) |>.ne,
    fun z m => (abs_sub _ _).trans (add_le_add (hM z m) (hL z m)), ?_⟩
  intro z m hz
  simp only [mem_union,not_or] at hz
  simp [hs z m hz.1,ht z m hz.2]

private noncomputable def mass (N : Kernel Ω (Atom X)) (P : Measure Ω) (μ : Measure (Atom X))
    (p : ℝ) (G : Field X) := ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P

omit [IsSFiniteKernel N] [SigmaFinite μ] in
private lemma Bounded.first_finite {G : Field X} (h : Bounded μ G) :
    (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ := by
  obtain ⟨A,M,hA,hAf,hM,hs⟩ := h.bounds
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal M * μ A) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAf)
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal M * μ A ∂P := by
      apply lintegral_mono
      intro ω
      rw [← lintegral_indicator_const hA]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ A
      · simpa only [indicator_of_mem hz,Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hM z (N ω))
      · simp [hz, hs z (N ω) hz]
    _ = _ := by simp

private lemma bounded_sub_ae (hN : MeckeOn univ N P μ) {G H : Field X}
    (g : Bounded μ G) (h : Bounded μ H) :
    (fun ω => compInt (fun z m => G z m - H z m) μ (N ω)) =ᵐ[P]
      fun ω => compInt G μ (N ω) - compInt H μ (N ω) := by
  filter_upwards [ae_integrable_of_mecke hN g.meas (by simp) g.pred g.first_finite,
    ae_integrable_of_mecke hN h.meas (by simp) h.pred h.first_finite] with ω h1 h2
  exact compInt_sub h1.1 h2.1 h1.2 h2.2


omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
private lemma mass_prod {G : Field X} (hm : Measurable (uncurry G)) (p : ℝ) :
    mass N P μ p G = ∫⁻ v : Ω × Atom X, ‖G v.2 (N v.1)‖ₑ ^ p ∂P.prod μ :=
  (lintegral_prod _ (((measurable_comp_kernel (N := N) hm).comp measurable_swap).eNorm.pow_const p).aemeasurable).symm

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] [SigmaFinite μ] in
private lemma mass_mono {p : ℝ} (hp : 0 ≤ p) {G H : Field X}
    (he : ∀ z m, ‖G z m‖ₑ ≤ ‖H z m‖ₑ) : mass N P μ p G ≤ mass N P μ p H :=
  lintegral_mono fun ω => lintegral_mono fun z => ENNReal.rpow_le_rpow (he z (N ω)) hp

private lemma trunc_le (G : Field X) (n : ℕ) (z : Atom X) (m : Measure (Atom X)) :
    ‖truncation μ G n z m‖ₑ ≤ ‖G z m‖ₑ := by
  unfold truncation
  split <;> simp

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
private lemma mass_dct {G : Field X} (hm : Measurable (uncurry G)) {p : ℝ}
    (hp : 0 < p) (hi : mass N P μ p G ≠ ∞) {H : ℕ → Field X} {L : Field X}
    (hH : ∀ n, Measurable (uncurry (H n))) (hL : Measurable (uncurry L))
    (hb : ∀ n z m, ‖H n z m‖ₑ ≤ ‖G z m‖ₑ)
    (he : ∀ z m, ∀ᶠ n in atTop, H n z m = L z m) :
    Tendsto (fun n => mass N P μ p (H n)) atTop (𝓝 (mass N P μ p L)) := by
  simp_rw [mass_prod (hH _) p, mass_prod hL p]
  apply tendsto_lintegral_of_dominated_convergence (fun v : Ω × Atom X => ‖G v.2 (N v.1)‖ₑ ^ p)
  · intro n
    exact (((measurable_comp_kernel (N := N) (hH n)).comp measurable_swap).eNorm.pow_const p)
  · exact fun n => ae_of_all _ fun v => ENNReal.rpow_le_rpow (hb n v.2 (N v.1)) hp.le
  · rwa [← mass_prod hm]
  · exact ae_of_all _ fun v => tendsto_const_nhds.congr' ((he v.2 (N v.1)).mono fun n e => congrArg (fun r : ℝ => ‖r‖ₑ ^ p) e.symm)

private lemma tail_le (G : Field X) (n : ℕ) (z : Atom X) (m : Measure (Atom X)) :
    ‖G z m - truncation μ G n z m‖ₑ ≤ ‖G z m‖ₑ := by
  unfold truncation
  split <;> simp

private lemma diff_le_tail (G : Field X) {k n : ℕ} (hn : k ≤ n) (z : Atom X) (m : Measure (Atom X)) :
    ‖truncation μ G n z m - truncation μ G k z m‖ₑ ≤ ‖G z m - truncation μ G k z m‖ₑ := by
  by_cases hk : z ∈ spanningSets μ k ∧ |G z m| ≤ k
  · have h : z ∈ spanningSets μ n ∧ |G z m| ≤ n := ⟨monotone_spanningSets μ hn hk.1,
      hk.2.trans (by exact_mod_cast hn)⟩
    simp [truncation,h,hk]
  · rw [show truncation μ G k z m = 0 by simp [truncation,hk], sub_zero, sub_zero]
    exact trunc_le G n z m

private lemma bounded_sq (hN : MeckeOn univ N P μ) {G : Field X} (h : Bounded μ G) :
    (∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ (2:ℝ) ∂P) = mass N P μ 2 G := by
  obtain ⟨E,M,hE,hEf,hM,hs⟩ := h.bounds
  have H := lintegral_compInt_sq hN hE (subset_univ E) hEf h.meas hM hs h.pred
  have e (r : ℝ) : ENNReal.ofReal (r^2) = ‖r‖ₑ ^ (2:ℝ) := by
    rw [ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simpa only [e,mass] using H

/-- The compensated integral obtained by Lᵖ completion of the common sequence of
bounded finite-intensity integrands. Versions are unique up to almost sure equality. -/
structure IsCompensatedLpIntegral (N : Kernel Ω (Atom X)) (P : Measure Ω) (μ : Measure (Atom X))
    [SigmaFinite μ] (p : ℝ) (G : Atom X → Measure (Atom X) → ℝ) (J : Ω → ℝ) : Prop where
  memLp : MemLp J (ENNReal.ofReal p) P
  converges : Tendsto (fun n => eLpNorm (fun ω => compInt (truncation μ G n) μ (N ω) - J ω)
    (ENNReal.ofReal p) P) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
private lemma norm_formula {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hm : AEStronglyMeasurable f P) :
    eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) ^ (1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]

omit [IsProbabilityMeasure P] in
private lemma moment_formula {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hm : AEStronglyMeasurable f P) :
    (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) = eLpNorm f (ENNReal.ofReal p) P ^ p := by
  rw [norm_formula hp hm, ← ENNReal.rpow_mul,one_div_mul_cancel hp.ne', ENNReal.rpow_one]


private lemma complete (hN : MeckeOn univ N P μ) {G : Field X} (hm : Measurable (uncurry G))
    (hpred : IsPredictableFun G) {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hi : mass N P μ p G ≠ ∞)
    (bound : ∀ {H : Field X}, Bounded μ H →
      (∫⁻ ω, ‖compInt H μ (N ω)‖ₑ ^ p ∂P) ≤ C * mass N P μ p H) :
    ∃ J : Ω → ℝ, IsCompensatedLpIntegral N P μ p G J ∧
      Tendsto (fun n => ∫⁻ ω, ‖compInt (truncation μ G n) μ (N ω)‖ₑ ^ p ∂P) atTop
        (𝓝 (∫⁻ ω, ‖J ω‖ₑ ^ p ∂P)) := by
  let H := truncation μ G
  let F := fun n ω => compInt (H n) μ (N ω)
  have hp0 := zero_lt_one.trans hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hb (n : ℕ) : Bounded μ (H n) := trunc_bounded hm hpred n
  have hf (n : ℕ) : Measurable (F n) := measurable_compInt_kernel N (hb n).meas
  have hmem (n : ℕ) : MemLp (F n) (ENNReal.ofReal p) P := by
    rw [memLp_iff, norm_formula hp0 (hf n).aestronglyMeasurable]
    exact (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC
        (ne_top_of_le_ne_top hi (mass_mono hp0.le (trunc_le G n)))) (bound (hb n)))).lt_top
  let A := fun n => (hmem n).toLp (F n)
  let tail := fun n => mass N P μ p (fun z m => G z m - H n z m)
  have ht : Tendsto tail atTop (𝓝 0) := by
    have h := mass_dct hm hp0 hi (H := fun n z m => G z m - H n z m) (L := fun _ _ => 0)
      (fun n => hm.sub (hb n).meas) measurable_const (tail_le G)
      (fun z m => (trunc_eventually (μ := μ) G z m).mono fun n hn => sub_eq_zero.mpr hn.symm)
    simpa only [tail,mass,eNorm_zero,ENNReal.zero_rpow_of_pos hp0,lintegral_zero] using h
  have ht' : Tendsto (fun n => (C * tail n) ^ (1/p)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := C) ht (Or.inr hC)
    simpa only [Function.comp_def,mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using
      (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp h
  have hc : CauchySeq A := by
    apply EMetric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := (ht'.eventually_lt_const hε).exists
    refine ⟨k, fun n hn => lt_of_le_of_lt ?_ hk⟩
    change edist ((hmem n).toLp (F n)) ((hmem k).toLp (F k)) ≤ _
    rw [Lp.edist_toLp_toLp, norm_formula hp0 ((hf n).sub (hf k)).aestronglyMeasurable]
    apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hp0).le
    have he := bounded_sub_ae hN (hb n) (hb k)
    have eqI := lintegral_congr_ae (he.mono fun ω e => congrArg (fun r : ℝ => ‖r‖ₑ ^ p) e)
    exact eqI.symm.le.trans ((bound ((hb n).sub (hb k))).trans
      (mul_le_mul_right (mass_mono hp0.le (diff_le_tail G hn)) C))
  obtain ⟨J,hJ⟩ := cauchySeq_tendsto_of_complete hc
  have hJm := (Lp.memLp J).aestronglyMeasurable
  refine ⟨J, ⟨Lp.memLp J, ?_⟩, ?_⟩
  · apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' A J).mp hJ).congr
    intro n
    exact eLpNorm_congr_ae ((hmem n).coeFn_toLp.sub (ae_eq_refl (J : Ω → ℝ)))
  · have h := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
        ((continuous_eNorm.tendsto J).comp hJ)
    change Tendsto (fun n => ∫⁻ ω, ‖F n ω‖ₑ ^ p ∂P) atTop _
    simp_rw [moment_formula hp0 (hf _).aestronglyMeasurable, moment_formula hp0 hJm]
    change Tendsto (fun n => ‖(hmem n).toLp (F n)‖ₑ ^ p) atTop (𝓝 (‖J‖ₑ ^ p)) at h
    simp_rw [Lp.eNorm_toLp] at h
    simpa only [Lp.eNorm_def] using h

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
private lemma mass_trunc_tendsto {p : ℝ} {G : Field X} (hm : Measurable (uncurry G))
    (hp : 0 < p) (hi : mass N P μ p G ≠ ∞) :
    Tendsto (fun n => mass N P μ p (truncation μ G n)) atTop (𝓝 (mass N P μ p G)) :=
  mass_dct hm hp hi (trunc_meas hm) hm (trunc_le G) (trunc_eventually G)

/-- Equation (A.2). A finite second moment suffices for existence and the exact
isometry, with no bound on the integrand or finite-intensity support assumption. -/
theorem exists_isometry (hN : MeckeOn univ N P μ) {G : Atom X → Measure (Atom X) → ℝ}
    (hm : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ (2:ℕ) ∂μ ∂P) ≠ ∞) :
    ∃ J : Ω → ℝ, IsCompensatedLpIntegral N P μ 2 G J ∧
      (∫⁻ ω, ‖J ω‖ₑ ^ (2:ℕ) ∂P) = ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ (2:ℕ) ∂μ ∂P := by
  have hfin : mass N P μ 2 G ≠ ∞ := by simpa only [mass,ENNReal.rpow_two] using hi
  obtain ⟨J,hJ,hlim⟩ := complete hN hm hp (p := 2) (by norm_num) (C := 1) ENNReal.one_ne_top
    hfin (fun h => by rw [one_mul, bounded_sq hN h])
  have h := mass_trunc_tendsto hm (by norm_num : (0:ℝ) < 2) hfin
  have he := tendsto_nhds_unique hlim (h.congr fun n => (bounded_sq hN (trunc_bounded hm hp n)).symm)
  exact ⟨J,hJ,by simpa only [mass,ENNReal.rpow_two] using he⟩

/-- Final bound of (A.3), with only the p-th moment finite. The explicit constant
is inherited from the finite-integrand estimate. -/
theorem exists_moment_bound (hN : MeckeOn univ N P μ) {G : Atom X → Measure (Atom X) → ℝ}
    (hm : Measurable (uncurry G)) (hpred : IsPredictableFun G) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P) ≠ ∞) :
    ∃ J : Ω → ℝ, IsCompensatedLpIntegral N P μ p G J ∧
      (∫⁻ ω, ‖J ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (p * (2^p/(2-p) + 2^(p+1)/(p-1))) *
        ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P := by
  let C := ENNReal.ofReal (p * (2^p/(2-p) + 2^(p+1)/(p-1)))
  have bound {H : Field X} (h : Bounded μ H) :
      (∫⁻ ω, ‖compInt H μ (N ω)‖ₑ ^ p ∂P) ≤ C * mass N P μ p H :=
    lintegral_compInt_rpow_le_of_sigmaFinite hN .univ h.meas (by simp) h.pred h.first_finite hp hp2
  obtain ⟨J,hJ,hlim⟩ := complete hN hm hpred hp (C := C) ENNReal.ofReal_ne_top hi bound
  have h := ENNReal.Tendsto.const_mul (a := C) (mass_trunc_tendsto hm (zero_lt_one.trans hp) hi)
    (Or.inr ENNReal.ofReal_ne_top)
  exact ⟨J,hJ,le_of_tendsto_of_tendsto' hlim h fun n => bound (trunc_bounded hm hpred n)⟩


omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
/-- Completing the same field in two admissible exponents gives the same random
variable almost surely. In particular each fixed-exponent version is unique. -/
theorem IsCompensatedLpIntegral.ae_unique {G : Atom X → Measure (Atom X) → ℝ} {p q : ℝ}
    {J K : Ω → ℝ} (hp : 0 < p) (hq : 0 < q) (hJ : IsCompensatedLpIntegral N P μ p G J)
    (hK : IsCompensatedLpIntegral N P μ q G K) : J =ᵐ[P] K :=
  tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hJ.converges)
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hK.converges)

/-- On the common L¹ domain the completed integral agrees with the pathwise
difference of the atom and intensity integrals. -/
theorem IsCompensatedLpIntegral.ae_eq_compInt (hN : MeckeOn univ N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hm : Measurable (uncurry G)) (hpred : IsPredictableFun G)
    {p : ℝ} (hp : 0 < p) {J : Ω → ℝ} (hJ : IsCompensatedLpIntegral N P μ p G J)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P) ≠ ∞) :
    J =ᵐ[P] fun ω => compInt G μ (N ω) := by
  apply tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hJ.converges)
  apply tendstoInMeasure_of_tendsto_ae (fun n => (measurable_compInt_kernel N (trunc_meas hm n)).aestronglyMeasurable)
  filter_upwards [ae_integrable_of_mecke hN hm (by simp) hpred hi] with ω hω
  have hlim (ν : Measure (Atom X)) (hν : Integrable (fun z => G z (N ω)) ν) :
      Tendsto (fun n => ∫ z, truncation μ G n z (N ω) ∂ν) atTop (𝓝 (∫ z, G z (N ω) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖G z (N ω)‖)
    · exact fun n => ((trunc_meas (μ := μ) hm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact hν.norm
    · intro n
      apply ae_of_all
      intro z
      unfold truncation
      split <;> simp
    · exact ae_of_all _ fun z => tendsto_const_nhds.congr' ((trunc_eventually (μ := μ) G z (N ω)).mono fun _ e => e.symm)
  exact (hlim _ hω.1).sub (hlim _ hω.2)

private lemma real_moment {A : Type*} [MeasurableSpace A] {ν : Measure A} {f : A → ℝ}
    (hf : AEMeasurable f ν) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ a, ‖f a‖ₑ ^ p ∂ν).toReal = ∫ a, |f a| ^ p ∂ν := by
  have h := integral_toReal (hf.eNorm.pow_const p)
    (ae_of_all _ fun a => (ENNReal.rpow_ne_top_of_nonneg hp (eNorm_ne_top)).lt_top)
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun a => ?_))
  change (‖f a‖ₑ ^ p).toReal = |f a| ^ p
  rw [← ENNReal.toReal_rpow,toReal_eNorm,Real.norm_eq_abs]

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
private lemma real_mass {G : Field X} (hm : Measurable (uncurry G)) {p : ℝ} (hp : 0 ≤ p)
    (hi : mass N P μ p G ≠ ∞) :
    (mass N P μ p G).toReal = ∫ ω, ∫ z, |G z (N ω)| ^ p ∂μ ∂P := by
  have hu := (((measurable_comp_kernel (N := N) hm).comp measurable_swap).eNorm.pow_const p).lintegral_prod_right' (ν := μ)
  have h := integral_toReal (μ := P) (f := fun ω => ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ)
    hu.aemeasurable (ae_lt_top hu hi)
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  exact real_moment (ν := μ) (f := fun z => G z (N ω))
    ((hm.comp (measurable_id.prodMk measurable_const)).aemeasurable) hp

/-- (A.2) in real expectation notation, for every version of the completed integral. -/
theorem IsCompensatedLpIntegral.isometry (hN : MeckeOn univ N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hm : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ (2:ℕ) ∂μ ∂P) ≠ ∞)
    {J : Ω → ℝ} (hJ : IsCompensatedLpIntegral N P μ 2 G J) :
    (∫ ω, (J ω)^2 ∂P) = ∫ ω, ∫ z, (G z (N ω))^2 ∂μ ∂P := by
  obtain ⟨K,hK,he⟩ := exists_isometry hN hm hp hi
  have hjk := hJ.ae_unique (by norm_num) (by norm_num) hK
  have hfin : mass N P μ 2 G ≠ ∞ := by simpa only [mass,ENNReal.rpow_two] using hi
  have eqn : (∫⁻ ω, ‖J ω‖ₑ ^ (2:ℝ) ∂P) = mass N P μ 2 G := by
    have e := lintegral_congr_ae (hjk.mono fun ω h => congrArg (fun r : ℝ => ‖r‖ₑ ^ (2:ℕ)) h)
    simpa only [mass,ENNReal.rpow_two] using e.trans he
  have h := (real_moment hJ.memLp.aestronglyMeasurable.aemeasurable (by norm_num : (0:ℝ) ≤ 2)).symm.trans
    ((congrArg ENNReal.toReal eqn).trans (real_mass hm (by norm_num) hfin))
  simpa only [Real.rpow_two,sq_abs] using h

/-- Final inequality of (A.3) in real expectation notation, for any completed version. -/
theorem IsCompensatedLpIntegral.moment_bound (hN : MeckeOn univ N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hm : Measurable (uncurry G)) (hpred : IsPredictableFun G)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (hi : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P) ≠ ∞)
    {J : Ω → ℝ} (hJ : IsCompensatedLpIntegral N P μ p G J) :
    (∫ ω, |J ω| ^ p ∂P) ≤ (p * (2^p/(2-p) + 2^(p+1)/(p-1))) *
      ∫ ω, ∫ z, |G z (N ω)| ^ p ∂μ ∂P := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨K,hK,he⟩ := exists_moment_bound hN hm hpred hp hp2 hi
  have hjk := hJ.ae_unique hp0 hp0 hK
  have e := lintegral_congr_ae (hjk.mono fun ω h => congrArg (fun r : ℝ => ‖r‖ₑ ^ p) h)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi) (e.le.trans he)
  have hC : 0 ≤ p * (2^p/(2-p) + 2^(p+1)/(p-1)) := by positivity [sub_pos.mpr hp2,sub_pos.mpr hp]
  rw [real_moment hJ.memLp.aestronglyMeasurable.aemeasurable hp0.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC] at hb
  rw [← real_mass (N := N) hm hp0.le hi]
  exact hb

end StablePAM.CompensatedCompletion

