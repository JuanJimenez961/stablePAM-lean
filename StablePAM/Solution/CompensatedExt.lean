/-
Compensated integrals: integrability, linearity, and the `Lᵖ` inequality for integrands that
do not vanish outside a set of finite intensity.

* `ae_integrable_of_mecke`: if `G` is predictable, vanishes outside `S`, and
  `E ∫ |G(p,N)| μ(dp) < ∞`, then almost surely `p ↦ G(p,N)` is integrable for `N` and for `μ`.
* `compInt_sub`, `compInt_add`: linearity of `J(G) = ∫ G dN − ∫ G dμ` at a configuration where
  the integrands are integrable.
* `lintegral_compInt_rpow_le_of_sigmaFinite`: `E|J(G)|^q ≤ C_q E ∫ |G|^q dμ`, `1 < q < 2`, for
  σ-finite `μ`, without the finite-support hypothesis of `lintegral_compInt_rpow_le`.  Proof:
  `G_k = G 1_{E_k}` for the spanning sets `E_k` of `μ`; `J(G_k) → J(G)` almost surely by
  dominated convergence; Fatou.
-/
import StablePAM.Solution.Compensated

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} {μ : Measure (Atom X)}

omit [IsSFiniteKernel N] in
/-- `E ∫ |G(p,N)| N(dp) = E ∫ |G(p,N)| μ(dp)` for predictable `G` vanishing outside `S`. -/
lemma lintegral_enorm_mecke [SFinite P] [SFinite μ] {S : Set (Atom X)} (hM : MeckeOn S N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS : ∀ p m, p ∉ S → G p m = 0) (hpred : IsPredictableFun G) :
    ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P := by
  rw [hM.mecke (fun p m => ‖G p m‖ₑ) (fun p m hp => by rw [hGS p m hp]; simp)
    (measurable_comp_kernel hG).eNorm (measurable_comp_kernel_dirac hG).eNorm]
  simp_rw [hpred _ _ _ le_rfl]
  have hm : Measurable (uncurry fun (p : Atom X) (ω : Ω) => ‖G p (N ω)‖ₑ) :=
    (measurable_comp_kernel (N := N) hG).eNorm
  exact lintegral_lintegral_swap hm.aemeasurable

/-- Almost sure integrability of a predictable integrand, for `N` and for `μ`. -/
theorem ae_integrable_of_mecke [SFinite P] [SFinite μ] {S : Set (Atom X)} (hM : MeckeOn S N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS : ∀ p m, p ∉ S → G p m = 0) (hpred : IsPredictableFun G)
    (hint : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun p => G p (N ω)) (N ω) ∧ Integrable (fun p => G p (N ω)) μ := by
  have hm : ∀ ω, Measurable fun p => G p (N ω) := fun ω =>
    hG.comp (measurable_id.prodMk measurable_const)
  have h1m : Measurable fun ω => ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) := by
    have h := ((measurable_comp_kernel (N := N) hG).comp measurable_swap).eNorm
    exact h.lintegral_kernel_prod_right'
  have h2m : Measurable fun ω => ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ := by
    have h := (measurable_comp_kernel (N := N) hG).eNorm
    exact h.lintegral_prod_left'
  have hint1 : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) ∂P ≠ ∞ := by
    rw [lintegral_enorm_mecke hM hG hGS hpred]
    exact hint
  filter_upwards [ae_lt_top h1m hint1, ae_lt_top h2m hint] with ω h1 h2
  exact ⟨⟨(hm ω).aestronglyMeasurable, h1⟩, ⟨(hm ω).aestronglyMeasurable, h2⟩⟩

/-- Linearity of the compensated integral. -/
lemma compInt_sub {G₁ G₂ : Atom X → Measure (Atom X) → ℝ}
    {m : Measure (Atom X)}
    (h1m : Integrable (fun p => G₁ p m) m) (h2m : Integrable (fun p => G₂ p m) m)
    (h1μ : Integrable (fun p => G₁ p m) μ) (h2μ : Integrable (fun p => G₂ p m) μ) :
    compInt (fun p m => G₁ p m - G₂ p m) μ m = compInt G₁ μ m - compInt G₂ μ m := by
  unfold compInt
  rw [integral_sub h1m h2m, integral_sub h1μ h2μ]
  ring

lemma compInt_add {G₁ G₂ : Atom X → Measure (Atom X) → ℝ}
    {m : Measure (Atom X)}
    (h1m : Integrable (fun p => G₁ p m) m) (h2m : Integrable (fun p => G₂ p m) m)
    (h1μ : Integrable (fun p => G₁ p m) μ) (h2μ : Integrable (fun p => G₂ p m) μ) :
    compInt (fun p m => G₁ p m + G₂ p m) μ m = compInt G₁ μ m + compInt G₂ μ m := by
  unfold compInt
  rw [integral_add h1m h2m, integral_add h1μ h2μ]
  ring

/-- Dominated convergence for the compensated integral along an increasing exhaustion. -/
lemma tendsto_compInt_indicator {E : ℕ → Set (Atom X)}
    (hE : ∀ k, MeasurableSet (E k)) (hmono : Monotone E) (hU : ⋃ k, E k = univ)
    {G : Atom X → Measure (Atom X) → ℝ} {m : Measure (Atom X)}
    (hm : Integrable (fun p => G p m) m) (hμ : Integrable (fun p => G p m) μ) :
    Tendsto (fun k => compInt (fun p m => (E k).indicator (fun p => G p m) p) μ m) atTop
      (𝓝 (compInt G μ m)) := by
  have hpt : ∀ p, Tendsto (fun k => (E k).indicator (fun p => G p m) p) atTop (𝓝 (G p m)) := by
    intro p
    have hp : p ∈ ⋃ k, E k := by rw [hU]; trivial
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [indicator_of_mem (hmono hk hk₀)]
  have hb : ∀ k p, ‖(E k).indicator (fun p => G p m) p‖ ≤ ‖G p m‖ := fun k p =>
    norm_indicator_le_norm_self _ _
  have h1 : Tendsto (fun k => ∫ p, (E k).indicator (fun p => G p m) p ∂m) atTop
      (𝓝 (∫ p, G p m ∂m)) :=
    tendsto_integral_of_dominated_convergence (fun p => ‖G p m‖)
      (fun k => (hm.1.indicator (hE k))) hm.norm (fun k => Eventually.of_forall (hb k))
      (Eventually.of_forall hpt)
  have h2 : Tendsto (fun k => ∫ p, (E k).indicator (fun p => G p m) p ∂μ) atTop
      (𝓝 (∫ p, G p m ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun p => ‖G p m‖)
      (fun k => (hμ.1.indicator (hE k))) hμ.norm (fun k => Eventually.of_forall (hb k))
      (Eventually.of_forall hpt)
  exact h1.sub h2

/-- **`Lᵖ` inequality for compensated integrals, `1 < q < 2`, σ-finite intensity.**  For a
predictable `G` that vanishes outside a measurable `S` on which the Mecke equation holds, with
`E ∫ |G| dμ < ∞`: `E|J(G)|^q ≤ q (2^q/(2-q) + 2^{q+1}/(q-1)) E ∫ |G|^q dμ`. -/
theorem lintegral_compInt_rpow_le_of_sigmaFinite [IsFiniteMeasure P] [SigmaFinite μ]
    {S : Set (Atom X)} (hM : MeckeOn S N P μ) (hS : MeasurableSet S)
    {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS : ∀ p m, p ∉ S → G p m = 0) (hpred : IsPredictableFun G)
    (hint : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P ≠ ∞) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ q ∂P
      ≤ ENNReal.ofReal (q * (2 ^ q / (2 - q) + 2 ^ (q + 1) / (q - 1)))
        * ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ^ q ∂μ ∂P := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → Set (Atom X), E = spanningSets μ := ⟨_, rfl⟩
  have hE : ∀ k, MeasurableSet (E k) := fun k => hEdef ▸ measurableSet_spanningSets μ k
  have hmono : Monotone E := hEdef ▸ monotone_spanningSets μ
  have hU : ⋃ k, E k = univ := hEdef ▸ iUnion_spanningSets μ
  have hfin : ∀ k, μ (S ∩ E k) ≠ ∞ := fun k =>
    ne_top_of_le_ne_top (hEdef ▸ (measure_spanningSets_lt_top μ k).ne)
      (measure_mono inter_subset_right)
  obtain ⟨Gk, hGkdef⟩ : ∃ Gk : ℕ → Atom X → Measure (Atom X) → ℝ,
      Gk = fun k p m => (E k).indicator (fun p => G p m) p := ⟨_, rfl⟩
  have hGk : ∀ k, Measurable (uncurry (Gk k)) := fun k => by
    rw [hGkdef]
    have e : uncurry (fun p m => (E k).indicator (fun p => G p m) p)
        = {u : Atom X × Measure (Atom X) | u.1 ∈ E k}.indicator (uncurry G) := by
      funext u
      by_cases hu : u.1 ∈ E k
      · simp [uncurry, hu]
      · simp [uncurry, hu]
    rw [e]
    exact hG.indicator ((hE k).preimage measurable_fst)
  have hGkS : ∀ k p m, p ∉ S ∩ E k → Gk k p m = 0 := fun k p m hp => by
    rw [hGkdef]
    beta_reduce
    by_cases hpE : p ∈ E k
    · rw [indicator_of_mem hpE]
      exact hGS p m fun hpS => hp ⟨hpS, hpE⟩
    · rw [indicator_of_notMem hpE]
  have hpredk : ∀ k, IsPredictableFun (Gk k) := fun k p x m hpx => by
    rw [hGkdef]
    by_cases hpE : p ∈ E k
    · simp only [indicator_of_mem hpE]
      exact hpred p x m hpx
    · simp only [indicator_of_notMem hpE]
  have hle : ∀ k p m, ‖Gk k p m‖ₑ ≤ ‖G p m‖ₑ := fun k p m => by
    rw [hGkdef]
    by_cases hpE : p ∈ E k
    · simp only [indicator_of_mem hpE, le_rfl]
    · simp only [indicator_of_notMem hpE, eNorm_zero, zero_le]
  have hintk : ∀ k, ∫⁻ ω, ∫⁻ p, ‖Gk k p (N ω)‖ₑ ∂μ ∂P ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun p => hle k p _)
  have hbk : ∀ k, ∫⁻ ω, ‖compInt (Gk k) μ (N ω)‖ₑ ^ q ∂P
      ≤ ENNReal.ofReal (q * (2 ^ q / (2 - q) + 2 ^ (q + 1) / (q - 1)))
        * ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ^ q ∂μ ∂P := fun k =>
    (lintegral_compInt_rpow_le (hM.mono inter_subset_left) ((hS.inter (hE k)))
      le_rfl (hfin k) (hGk k) (hGkS k) (hpredk k) (hintk k) hq1 hq2).trans
      (mul_le_mul' le_rfl (lintegral_mono fun ω => lintegral_mono fun p =>
        ENNReal.rpow_le_rpow (hle k p _) hq0))
  have hJm : ∀ k, Measurable fun ω => ‖compInt (Gk k) μ (N ω)‖ₑ ^ q := fun k =>
    (measurable_compInt_kernel N (hGk k)).eNorm.pow_const q
  have hae : ∀ᵐ ω ∂P, ‖compInt G μ (N ω)‖ₑ ^ q
      = liminf (fun k => ‖compInt (Gk k) μ (N ω)‖ₑ ^ q) atTop := by
    filter_upwards [ae_integrable_of_mecke hM hG hGS hpred hint] with ω hω
    have h : Tendsto (fun k => compInt (Gk k) μ (N ω)) atTop (𝓝 (compInt G μ (N ω))) := by
      rw [hGkdef]
      exact tendsto_compInt_indicator hE hmono hU hω.1 hω.2
    have h' : Tendsto (fun k => ‖compInt (Gk k) μ (N ω)‖ₑ ^ q) atTop
        (𝓝 (‖compInt G μ (N ω)‖ₑ ^ q)) :=
      ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp h)
    exact h'.liminf_eq.symm
  rw [lintegral_congr_ae hae]
  refine (lintegral_liminf_le hJm).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbk)

end StablePAM
