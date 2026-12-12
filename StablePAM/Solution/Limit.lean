/-
The limit `a ↓ 0` of the cut-off solutions `u_{(a,∞)}` (towards Theorem 2.4 of the manuscript).

Cut-off levels `a 0 ≥ a 1 ≥ … > 0` split the marks into the bands
`(a 0, ∞), (a 1, a 0], (a 2, a 1], …`.  The sample space carries one independent Poisson
random measure for each band, and `levelSol k (t, x)` is the cut-off solution
`u_{(a_k, ∞)}(t, x)`, built from the atoms with marks in the bands `0, …, k`.

Main results:
* `martingale_levelSol`: `k ↦ u_{(a_k,∞)}(t,x)` is a martingale in the cut-off level;
* `ae_tendsto_limitSol`: it converges almost surely, to `limitSol`;
* `tendsto_eLpNorm_limitSol`, `integral_limitSol`: if the family is uniformly integrable,
  the convergence holds in `L¹` and the limit has mean one.

The uniform integrability is proved in `Existence.lean`, for `1 < α < min(2, 1 + 2/d)`
(`uniformIntegrable_levelSolReal_of_lt`), which gives Theorem 2.4 along the sequence `a k`
(`tendsto_levelSol`).  It also follows from a bound `sup_k E[u_{(a_k,∞)}(t,x)^p] < ∞` for some
`p > 1` (`tendsto_levelSol_of_moment_bound`).
-/
import Mathlib.Probability.Martingale.Convergence
import StablePAM.Solution.Model
import StablePAM.Solution.TwoSources

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

variable {d : ℕ}

/-! ### Bands of marks -/

/-- The bands of marks `(a 0, ∞), (a 1, a 0], (a 2, a 1], …`. -/
def band (a : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => Ioi (a 0)
  | k + 1 => Ioc (a (k + 1)) (a k)

lemma measurableSet_band (a : ℕ → ℝ) (k : ℕ) : MeasurableSet (band a k) := by
  cases k with
  | zero => exact measurableSet_Ioi
  | succ k => exact measurableSet_Ioc

/-- `β ∫_{(a 0, ∞)} z ν_α(dz) = m_{(a 0, ∞)}`. -/
lemma lintegral_weightTop_band_zero {α β : ℝ} {a : ℕ → ℝ} (hα : 1 < α) (hβ : 0 ≤ β)
    (ha : ∀ k, 0 < a k) :
    ∫⁻ z, weightTop β 0 z ∂((levyMeasure α).restrict (band a 0))
      = ENNReal.ofReal (massTop α β (a 0)) := by
  have e : ∀ z, (band a 0).indicator (weightTop β 0) z = weightTop β (a 0) z := by
    intro z
    unfold weightTop band
    by_cases hz : a 0 < z
    · rw [indicator_of_mem (show z ∈ Ioi (a 0) from hz),
        indicator_of_mem (show z ∈ Ioi (0 : ℝ) from (ha 0).trans hz),
        indicator_of_mem (show z ∈ Ioi (a 0) from hz)]
    · rw [indicator_of_notMem (show z ∉ Ioi (a 0) from hz),
        indicator_of_notMem (show z ∉ Ioi (a 0) from hz)]
  rw [← lintegral_indicator (measurableSet_band a 0)]
  simp_rw [e]
  exact lintegral_weightTop hα hβ (ha 0)

/-- `β ∫_{(a (k+1), a k]} z ν_α(dz) = m_{(a (k+1), a k]}`. -/
lemma lintegral_weightTop_band_succ {α β : ℝ} {a : ℕ → ℝ} (hα : 1 < α) (hβ : 0 ≤ β)
    (ha : ∀ k, 0 < a k) (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) :
    ∫⁻ z, weightTop β 0 z ∂((levyMeasure α).restrict (band a (k + 1)))
      = ENNReal.ofReal (mass α β (a (k + 1)) (a k)) := by
  have e : ∀ z, (band a (k + 1)).indicator (weightTop β 0) z = weight β (a (k + 1)) (a k) z := by
    intro z
    unfold weightTop weight band
    by_cases hz : z ∈ Ioc (a (k + 1)) (a k)
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ioi (0 : ℝ) from (ha (k + 1)).trans hz.1),
        indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [← lintegral_indicator (measurableSet_band a (k + 1))]
  simp_rw [e]
  exact lintegral_weight hα hβ (ha (k + 1)) (hanti k)

/-- The intensity `dr dy ν_α(dz)` restricted to the marks in the band `k`. -/
noncomputable def bandIntensity (d : ℕ) (α : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    Measure (Atom (Fin d → ℝ)) :=
  (volume : Measure ℝ).prod
    ((volume : Measure (Fin d → ℝ)).prod ((levyMeasure α).restrict (band a k)))

instance (d : ℕ) (α : ℝ) (a : ℕ → ℝ) (k : ℕ) : SFinite (bandIntensity d α a k) := by
  unfold bandIntensity
  infer_instance

/-! ### The sample space -/

/-- Sample space: one Poisson configuration for each band of marks. -/
abbrev BandSpace (d : ℕ) := ℕ → SeqConfig (Atom (Fin d → ℝ))

/-- The law of the Poisson configuration of the band `k`. -/
noncomputable def bandLaw (d : ℕ) (α : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    Measure (SeqConfig (Atom (Fin d → ℝ))) :=
  seqConfigMeasure (sfiniteSeq (bandIntensity d α a k))

instance (d : ℕ) (α : ℝ) (a : ℕ → ℝ) (k : ℕ) : IsProbabilityMeasure (bandLaw d α a k) := by
  unfold bandLaw
  infer_instance

/-- The product of the laws of the bands. -/
noncomputable def bandMeasure (d : ℕ) (α : ℝ) (a : ℕ → ℝ) : Measure (BandSpace d) :=
  Measure.infinitePi (bandLaw d α a)

instance (d : ℕ) (α : ℝ) (a : ℕ → ℝ) : IsProbabilityMeasure (bandMeasure d α a) := by
  unfold bandMeasure
  infer_instance

lemma satisfiesMecke_band (d : ℕ) (α : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    SatisfiesMecke (seqConfigKernel (Atom (Fin d → ℝ))) (bandLaw d α a k)
      (bandIntensity d α a k) :=
  satisfiesMecke_sfiniteSeq _

/-- The atoms with marks in the bands `0, …, k`, i.e. with marks larger than `a k`. -/
noncomputable def levelNoise (k : ℕ) (ω : BandSpace d) : Measure (Atom (Fin d → ℝ)) :=
  ∑ j : Fin (k + 1), seqConfigKernel (Atom (Fin d → ℝ)) (ω j)

instance (k : ℕ) (ω : BandSpace d) : SFinite (levelNoise k ω) := by
  unfold levelNoise
  exact Finset.sum_induction _ (fun m : Measure (Atom (Fin d → ℝ)) => SFinite m)
    (fun _ _ h1 h2 => by have := h1; have := h2; infer_instance) inferInstance
    (fun j _ => inferInstance)

lemma levelNoise_zero (ω : BandSpace d) :
    levelNoise 0 ω = seqConfigKernel (Atom (Fin d → ℝ)) (ω 0) := by
  simp [levelNoise]

lemma levelNoise_succ (k : ℕ) (ω : BandSpace d) :
    levelNoise (k + 1) ω = levelNoise k ω + seqConfigKernel (Atom (Fin d → ℝ)) (ω (k + 1)) := by
  unfold levelNoise
  rw [Fin.sum_univ_castSucc]
  simp

lemma levelNoise_update (k : ℕ) (ω : BandSpace d) (b : SeqConfig (Atom (Fin d → ℝ))) :
    levelNoise k (update ω (k + 1) b) = levelNoise k ω := by
  unfold levelNoise
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [update_of_ne (by have := j.2; omega)]

/-! ### The cut-off solutions -/

/-- The cut-off solution `u_{(a_k, ∞)}(t, x)`: the series (2.4) over the atoms with marks in
the bands `0, …, k`. -/
noncomputable def levelSol (α β : ℝ) (a : ℕ → ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ))
    (ω : BandSpace d) : ℝ≥0∞ :=
  sol heat (weightTop β 0) 0 (fun _ => 1) (massTop α β (a k)) (levelNoise k ω) q

/-- `levelSol k` as a function of the first `k + 1` coordinates. -/
noncomputable def levelSolFin (α β : ℝ) (a : ℕ → ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ))
    (η : Fin (k + 1) → SeqConfig (Atom (Fin d → ℝ))) : ℝ≥0∞ :=
  sol heat (weightTop β 0) 0 (fun _ => 1) (massTop α β (a k))
    (∑ j : Fin (k + 1), seqConfigKernel (Atom (Fin d → ℝ)) (η j)) q

lemma levelSol_eq (α β : ℝ) (a : ℕ → ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ)) (ω : BandSpace d) :
    levelSol α β a k q ω = levelSolFin α β a k q fun j : Fin (k + 1) => ω j := rfl

lemma measurable_levelSolFin (α β : ℝ) (a : ℕ → ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ)) :
    Measurable (levelSolFin (d := d) α β a k q) := by
  let K : Kernel (Fin (k + 1) → SeqConfig (Atom (Fin d → ℝ))) (Atom (Fin d → ℝ)) :=
    Kernel.sum fun j : Fin (k + 1) => (seqConfigKernel (Atom (Fin d → ℝ))).comap
      (fun η : Fin (k + 1) → SeqConfig (Atom (Fin d → ℝ)) => η j) (measurable_pi_apply j)
  have hK : ∀ η, K η = ∑ j : Fin (k + 1), seqConfigKernel (Atom (Fin d → ℝ)) (η j) := by
    intro η
    simp only [K, Kernel.sum_apply, Kernel.comap_apply]
    exact Measure.sum_fintype _
  have h := (measurable_sol_kernel heat (weightTop β 0) 0 (fun _ => (1 : ℝ≥0∞)) measurable_heat
    (measurable_weightTop β 0) measurable_const (massTop α β (a k)) K).comp
    (measurable_const.prodMk measurable_id :
      Measurable fun η : Fin (k + 1) → SeqConfig (Atom (Fin d → ℝ)) => (q, η))
  simp only [Function.comp_def, hK] at h
  exact h

lemma measurable_levelSol (α β : ℝ) (a : ℕ → ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ)) :
    Measurable (levelSol (d := d) α β a k q) := by
  have h := (measurable_levelSolFin α β a k q).comp
    (measurable_pi_iff.mpr fun j : Fin (k + 1) => measurable_pi_apply (j : ℕ) :
      Measurable fun ω : BandSpace d => fun j : Fin (k + 1) => ω j)
  exact h

variable {α β : ℝ} {a : ℕ → ℝ}

/-- **Martingale step.** Integrating out the atoms of the band `k + 1` in
`u_{(a_{k+1}, ∞)}(t, x)` gives `u_{(a_k, ∞)}(t, x)`. -/
lemma lintegral_levelSol_update (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1)
    (ω : BandSpace d) :
    ∫⁻ b, levelSol α β a (k + 1) q (update ω (k + 1) b) ∂(bandLaw d α a (k + 1))
      = levelSol α β a k q ω := by
  have hmass : massTop α β (a (k + 1)) = massTop α β (a k) + mass α β (a (k + 1)) (a k) := by
    rw [← mass_add_massTop α β (a (k + 1)) (a k)]
    ring
  have e : ∀ b, levelSol α β a (k + 1) q (update ω (k + 1) b)
      = sol heat (weightTop β 0) 0 (fun _ => 1)
          (massTop α β (a k) + mass α β (a (k + 1)) (a k))
          (levelNoise k ω + seqConfigKernel (Atom (Fin d → ℝ)) b) q := by
    intro b
    unfold levelSol
    rw [levelNoise_succ, levelNoise_update, update_self, hmass]
  simp_rw [e]
  exact lintegral_sol_add heat (weightTop β 0) 0 (fun _ => 1) (satisfiesMecke_band d α a (k + 1))
    isTransitionDensity_heat (measurable_weightTop β 0) (isHarmonic_one 0) (levelNoise k ω)
    (massTop α β (a k)) (mass_nonneg hα hβ (ha (k + 1)) (hanti k))
    (lintegral_weightTop_band_succ hα hβ ha hanti k) q hq

/-- `E[u_{(a_k, ∞)}(t, x)] = 1`. -/
theorem lintegral_levelSol (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, levelSol α β a k q ω ∂(bandMeasure d α a) = 1 := by
  induction k with
  | zero =>
    unfold bandMeasure
    rw [lintegral_infinitePi_update (bandLaw d α a) 0 (measurable_levelSol α β a 0 q)]
    have e : ∀ (ω : BandSpace d) (b : SeqConfig (Atom (Fin d → ℝ))),
        levelSol α β a 0 q (update ω 0 b)
          = sol heat (weightTop β 0) 0 (fun _ => 1) (massTop α β (a 0))
              (seqConfigKernel (Atom (Fin d → ℝ)) b) q := by
      intro ω b
      unfold levelSol
      rw [levelNoise_zero, update_self]
    simp_rw [e]
    rw [lintegral_sol heat (weightTop β 0) 0 (fun _ => 1) (satisfiesMecke_band d α a 0)
      isTransitionDensity_heat (measurable_weightTop β 0) (isHarmonic_one 0)
      (massTop_nonneg hα hβ (ha 0)) (lintegral_weightTop_band_zero hα hβ ha) q hq]
    simp
  | succ k ih =>
    unfold bandMeasure at ih ⊢
    rw [lintegral_infinitePi_update (bandLaw d α a) (k + 1)
      (measurable_levelSol α β a (k + 1) q)]
    simp_rw [lintegral_levelSol_update hα hβ ha hanti k q hq]
    exact ih

/-! ### The martingale in the cut-off level -/

/-- The filtration generated by the bands `0, …, k`. -/
noncomputable abbrev bandFiltration (d : ℕ) :
    @Filtration (BandSpace d) ℕ _ MeasurableSpace.pi :=
  Filtration.piLE (X := fun _ : ℕ => SeqConfig (Atom (Fin d → ℝ)))

lemma measurable_levelSol_piLE (α β : ℝ) (a : ℕ → ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ)) :
    Measurable[bandFiltration d k] (levelSol (d := d) α β a k q) := by
  have hρ : Measurable fun (η : (i : Set.Iic k) → SeqConfig (Atom (Fin d → ℝ)))
      (j : Fin (k + 1)) => η ⟨j, Nat.lt_succ_iff.mp j.2⟩ :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hπ := hρ.comp (comap_measurable
    (Preorder.restrictLe (π := fun _ : ℕ => SeqConfig (Atom (Fin d → ℝ))) k))
  exact (measurable_levelSolFin α β a k q).comp hπ

/-- An event of the bands `0, …, k` does not depend on the configuration of the band `k + 1`. -/
lemma update_mem_iff_of_measurableSet {k : ℕ} {s : Set (BandSpace d)}
    (hs : MeasurableSet[bandFiltration d k] s) (ω : BandSpace d)
    (b : SeqConfig (Atom (Fin d → ℝ))) : update ω (k + 1) b ∈ s ↔ ω ∈ s := by
  obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have e : Preorder.restrictLe (π := fun _ : ℕ => SeqConfig (Atom (Fin d → ℝ))) k
      (update ω (k + 1) b) = Preorder.restrictLe k ω := by
    funext j
    have hj : (j : ℕ) ≤ k := j.2
    simp only [Preorder.restrictLe_apply]
    rw [update_of_ne (by omega)]
  simp only [Set.mem_preimage, e]

/-- The cut-off solution `u_{(a_k, ∞)}(t, x)` as a real random variable. -/
noncomputable def levelSolReal (α β : ℝ) (a : ℕ → ℝ) (q : ℝ × (Fin d → ℝ)) (k : ℕ)
    (ω : BandSpace d) : ℝ :=
  (levelSol α β a k q ω).toReal

/-- **Martingale in the cut-off level.** `k ↦ u_{(a_k, ∞)}(t, x)` is a martingale with respect
to the filtration generated by the bands of marks. -/
theorem martingale_levelSol (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    Martingale (levelSolReal (d := d) α β a q) (bandFiltration d) (bandMeasure d α a) := by
  have hadp : StronglyAdapted (bandFiltration d) (levelSolReal (d := d) α β a q) := fun k =>
    (ENNReal.measurable_toReal.comp (measurable_levelSol_piLE α β a k q)).stronglyMeasurable
  have hlint : ∀ k, ∫⁻ ω, levelSol α β a k q ω ∂(bandMeasure d α a) = 1 := fun k =>
    lintegral_levelSol hα hβ ha hanti k q hq
  have hne : ∀ k, ∫⁻ ω, levelSol α β a k q ω ∂(bandMeasure d α a) ≠ ∞ := fun k => by
    rw [hlint k]
    exact ENNReal.one_ne_top
  have hint : ∀ k, Integrable (levelSolReal (d := d) α β a q k) (bandMeasure d α a) := fun k =>
    integrable_toReal_of_lintegral_ne_top (measurable_levelSol α β a k q).aemeasurable (hne k)
  have hfin : ∀ k, ∀ᵐ ω ∂(bandMeasure d α a), levelSol α β a k q ω < ∞ := fun k =>
    ae_lt_top (measurable_levelSol α β a k q) (hne k)
  refine martingale_nat hadp hint fun k => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq ((bandFiltration d).le k) (hint (k + 1))
    (fun s _ _ => (hint k).integrableOn) (fun s hs _ => ?_) (hadp k).aestronglyMeasurable
  have hs' : MeasurableSet s := (bandFiltration d).le k s hs
  have h1 : ∫ ω in s, levelSolReal α β a q k ω ∂(bandMeasure d α a)
      = (∫⁻ ω in s, levelSol α β a k q ω ∂(bandMeasure d α a)).toReal :=
    integral_toReal (measurable_levelSol α β a k q).aemeasurable (ae_restrict_of_ae (hfin k))
  have h2 : ∫ ω in s, levelSolReal α β a q (k + 1) ω ∂(bandMeasure d α a)
      = (∫⁻ ω in s, levelSol α β a (k + 1) q ω ∂(bandMeasure d α a)).toReal :=
    integral_toReal (measurable_levelSol α β a (k + 1) q).aemeasurable
      (ae_restrict_of_ae (hfin (k + 1)))
  rw [h1, h2]
  congr 1
  rw [← lintegral_indicator hs', ← lintegral_indicator hs']
  unfold bandMeasure
  rw [lintegral_infinitePi_update (bandLaw d α a) (k + 1)
    ((measurable_levelSol α β a (k + 1) q).indicator hs')]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ s
  · have e : ∀ b, s.indicator (levelSol α β a (k + 1) q) (update ω (k + 1) b)
        = levelSol α β a (k + 1) q (update ω (k + 1) b) := fun b =>
      indicator_of_mem ((update_mem_iff_of_measurableSet hs ω b).mpr hω) _
    simp_rw [e]
    rw [indicator_of_mem hω, lintegral_levelSol_update hα hβ ha hanti k q hq]
  · have e : ∀ b, s.indicator (levelSol α β a (k + 1) q) (update ω (k + 1) b) = 0 := fun b =>
      indicator_of_notMem (fun h => hω ((update_mem_iff_of_measurableSet hs ω b).mp h)) _
    simp_rw [e]
    rw [indicator_of_notMem hω, lintegral_zero]

/-! ### The limit `a ↓ 0` -/

/-- The limit of the cut-off solutions `u_{(a_k, ∞)}(t, x)` as `k → ∞`. -/
noncomputable def limitSol (α β : ℝ) (a : ℕ → ℝ) (q : ℝ × (Fin d → ℝ)) : BandSpace d → ℝ :=
  (bandFiltration d).limitProcess (levelSolReal (d := d) α β a q) (bandMeasure d α a)

lemma eLpNorm_levelSolReal_le (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (k : ℕ) :
    eLpNorm (levelSolReal (d := d) α β a q k) 1 (bandMeasure d α a) ≤ 1 := by
  have hmeas : AEStronglyMeasurable (levelSolReal (d := d) α β a q k) (bandMeasure d α a) :=
    (measurable_levelSol α β a k q).ennreal_toReal.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← lintegral_levelSol hα hβ ha hanti k q hq]
  refine lintegral_mono fun ω => ?_
  rw [levelSolReal, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

lemma iSup_eLpNorm_levelSolReal_lt_top (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ⨆ k, eLpNorm (levelSolReal (d := d) α β a q k) 1 (bandMeasure d α a) < ∞ :=
  lt_of_le_of_lt (iSup_le fun k => eLpNorm_levelSolReal_le hα hβ ha hanti q hq k)
    ENNReal.one_lt_top

/-- **Almost sure convergence.** The cut-off solutions `u_{(a_k, ∞)}(t, x)` converge almost
surely as `k → ∞`. -/
theorem ae_tendsto_limitSol (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂(bandMeasure d α a),
      Tendsto (fun k => levelSolReal α β a q k ω) atTop (𝓝 (limitSol α β a q ω)) :=
  (martingale_levelSol hα hβ ha hanti q hq).submartingale.ae_tendsto_limitProcess
    (iSup_eLpNorm_levelSolReal_lt_top hα hβ ha hanti q hq)

/-- The limit is nonnegative. -/
theorem limitSol_nonneg (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂(bandMeasure d α a), 0 ≤ limitSol α β a q ω := by
  filter_upwards [ae_tendsto_limitSol hα hβ ha hanti q hq] with ω hω
  exact ge_of_tendsto' hω fun k => ENNReal.toReal_nonneg

/-- The limit is integrable. -/
theorem integrable_limitSol (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    Integrable (limitSol (d := d) α β a q) (bandMeasure d α a) :=
  memLp_one_iff_integrable.mp (Filtration.memLp_limitProcess_of_eLpNorm_bdd
    (fun k => ((martingale_levelSol hα hβ ha hanti q hq).integrable k).aestronglyMeasurable)
    (iSup_eLpNorm_levelSolReal_lt_top hα hβ ha hanti q hq))

/-- **Convergence in `L¹`.** If the cut-off solutions `u_{(a_k, ∞)}(t, x)` are uniformly
integrable, they converge in `L¹` to `limitSol`. -/
theorem tendsto_eLpNorm_limitSol (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1)
    (hUI : UniformIntegrable (levelSolReal (d := d) α β a q) 1 (bandMeasure d α a)) :
    Tendsto (fun k => eLpNorm (levelSolReal α β a q k - limitSol α β a q) 1 (bandMeasure d α a))
      atTop (𝓝 0) :=
  (martingale_levelSol hα hβ ha hanti q hq).submartingale.tendsto_eLpNorm_one_limitProcess hUI

/-- **Mean one.** If the cut-off solutions `u_{(a_k, ∞)}(t, x)` are uniformly integrable, the
limit has mean one. -/
theorem integral_limitSol (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1)
    (hUI : UniformIntegrable (levelSolReal (d := d) α β a q) 1 (bandMeasure d α a)) :
    ∫ ω, limitSol α β a q ω ∂(bandMeasure d α a) = 1 := by
  have hm := martingale_levelSol hα hβ ha hanti q hq
  have hL1 := tendsto_eLpNorm_limitSol hα hβ ha hanti q hq hUI
  have hint := integrable_limitSol (d := d) hα hβ ha hanti q hq
  have hF : Tendsto (fun k => ∫⁻ ω, ‖levelSolReal α β a q k ω - limitSol α β a q ω‖ₑ
      ∂(bandMeasure d α a)) atTop (𝓝 0) := by
    have e : ∀ k, eLpNorm (levelSolReal α β a q k - limitSol α β a q) 1 (bandMeasure d α a)
        = ∫⁻ ω, ‖levelSolReal α β a q k ω - limitSol α β a q ω‖ₑ ∂(bandMeasure d α a) :=
      fun k => eLpNorm_one_eq_lintegral_eNorm
        ((hm.integrable k).aestronglyMeasurable.sub hint.aestronglyMeasurable)
    simp_rw [e] at hL1
    exact hL1
  have hlim := tendsto_integral_of_L1 (limitSol (d := d) α β a q) hint.aestronglyMeasurable
    (Eventually.of_forall fun k => hm.integrable k) hF
  have hconst : ∀ k, ∫ ω, levelSolReal α β a q k ω ∂(bandMeasure d α a) = 1 := by
    intro k
    have hne : ∫⁻ ω, levelSol α β a k q ω ∂(bandMeasure d α a) ≠ ∞ := by
      rw [lintegral_levelSol hα hβ ha hanti k q hq]
      exact ENNReal.one_ne_top
    have h := integral_toReal (measurable_levelSol α β a k q).aemeasurable
      (ae_lt_top (measurable_levelSol α β a k q) hne)
    rw [lintegral_levelSol hα hβ ha hanti k q hq] at h
    simpa [levelSolReal] using h
  simp_rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Uniform integrability from a moment bound -/

/-- A sequence of nonnegative random variables that is bounded in `L^p` for some `p > 1` is
uniformly integrable. -/
theorem uniformIntegrable_toReal_of_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : ℕ → Ω → ℝ≥0∞} (hU : ∀ k, Measurable (U k)) {p : ℝ}
    (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ k, ∫⁻ ω, U k ω ^ p ∂μ ≤ C) :
    UniformIntegrable (fun k ω => (U k ω).toReal) 1 μ := by
  have hp0 : 0 < p - 1 := by linarith
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun k => (hU k).ennreal_toReal.aestronglyMeasurable) fun ε hε => ?_
  by_cases hεtop : ε = ∞
  · exact ⟨0, fun k => by rw [hεtop]; exact le_top⟩
  have hMtop : C / ε ≠ ∞ := ENNReal.div_ne_top hC hε.ne'
  have hLtop : (C / ε) ^ (p - 1)⁻¹ + 1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp0.le) hMtop, ENNReal.one_ne_top⟩
  set L : ℝ≥0∞ := (C / ε) ^ (p - 1)⁻¹ + 1 with hL
  have hLpow : C / ε ≤ L ^ (p - 1) := by
    calc C / ε = ((C / ε) ^ (p - 1)⁻¹) ^ (p - 1) := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
      _ ≤ L ^ (p - 1) := ENNReal.rpow_le_rpow le_self_add hp0.le
  have hL1 : 1 ≤ L := le_add_self
  have hLp0 : L ^ (p - 1) ≠ 0 := by
    have : (1 : ℝ≥0∞) ≤ L ^ (p - 1) := by
      calc (1 : ℝ≥0∞) = 1 ^ (p - 1) := (ENNReal.one_rpow _).symm
        _ ≤ L ^ (p - 1) := ENNReal.rpow_le_rpow hL1 hp0.le
    exact (lt_of_lt_of_le zero_lt_one this).ne'
  have hLptop : L ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hLtop
  refine ⟨L.toNNReal, fun k => ?_⟩
  have hLcoe : ((L.toNNReal : NNReal) : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
  have hmeas_ind : AEStronglyMeasurable
      ({ω | L.toNNReal ≤ ‖(U k ω).toReal‖₊}.indicator fun ω => (U k ω).toReal) μ :=
    ((hU k).ennreal_toReal.indicator
      (measurableSet_le measurable_const (hU k).ennreal_toReal.nnNorm)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas_ind]
  calc ∫⁻ ω, ‖{ω | L.toNNReal ≤ ‖(U k ω).toReal‖₊}.indicator
          (fun ω => (U k ω).toReal) ω‖ₑ ∂μ
      ≤ ∫⁻ ω, U k ω ^ p * (L ^ (p - 1))⁻¹ ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : L.toNNReal ≤ ‖(U k ω).toReal‖₊
        · rw [indicator_of_mem (show ω ∈ {ω | L.toNNReal ≤ ‖(U k ω).toReal‖₊} from hω)]
          have h1 : ‖(U k ω).toReal‖ₑ ≤ U k ω := by
            rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
            exact ENNReal.ofReal_toReal_le
          have h2 : L ≤ U k ω := by
            calc L = ((L.toNNReal : NNReal) : ℝ≥0∞) := hLcoe.symm
              _ ≤ ((‖(U k ω).toReal‖₊ : NNReal) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hω
              _ = ‖(U k ω).toReal‖ₑ := rfl
              _ ≤ U k ω := h1
          rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hLp0) (Or.inl hLptop)]
          calc ‖(U k ω).toReal‖ₑ * L ^ (p - 1) ≤ U k ω * U k ω ^ (p - 1) :=
                mul_le_mul' h1 (ENNReal.rpow_le_rpow h2 hp0.le)
            _ = U k ω ^ p := by
                have e : p = 1 + (p - 1) := by ring
                conv_rhs => rw [e, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp0.le,
                  ENNReal.rpow_one]
        · rw [indicator_of_notMem (show ω ∉ {ω | L.toNNReal ≤ ‖(U k ω).toReal‖₊} from hω)]
          simp
    _ = (∫⁻ ω, U k ω ^ p ∂μ) * (L ^ (p - 1))⁻¹ := lintegral_mul_const _ ((hU k).pow_const p)
    _ ≤ C * (L ^ (p - 1))⁻¹ := mul_le_mul' (h k) le_rfl
    _ ≤ ε := by
        rw [← div_eq_mul_inv]
        refine ENNReal.div_le_of_le_mul ?_
        calc C = ε * (C / ε) := (ENNReal.mul_div_cancel hε.ne' hεtop).symm
          _ ≤ ε * L ^ (p - 1) := mul_le_mul' le_rfl hLpow

/-- The moment bound (2.19), `sup_k E[u_{(a_k,∞)}(t,x)^p] < ∞` for some `p > 1`, gives the
uniform integrability of the cut-off solutions. -/
theorem uniformIntegrable_levelSolReal (q : ℝ × (Fin d → ℝ)) {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ k, ∫⁻ ω, levelSol α β a k q ω ^ p ∂(bandMeasure d α a) ≤ C) :
    UniformIntegrable (levelSolReal (d := d) α β a q) 1 (bandMeasure d α a) :=
  uniformIntegrable_toReal_of_lintegral_rpow_le (fun k => measurable_levelSol α β a k q) hp hC h

/-- **Theorem 2.4, reduced to the moment bound (2.19).** Let `α > 1`, `β ≥ 0`, and let
`a 0 ≥ a 1 ≥ … > 0` be cut-off levels. If `sup_k E[u_{(a_k,∞)}(t,x)^p] < ∞` for some `p > 1`,
then `u_{(a_k,∞)}(t,x)` converges almost surely and in `L¹` to `limitSol`, which is
nonnegative and has mean one. -/
theorem tendsto_levelSol_of_moment_bound (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ k, ∫⁻ ω, levelSol α β a k q ω ^ p ∂(bandMeasure d α a) ≤ C) :
    (∀ᵐ ω ∂(bandMeasure d α a),
        Tendsto (fun k => levelSolReal α β a q k ω) atTop (𝓝 (limitSol α β a q ω)))
      ∧ Tendsto (fun k => eLpNorm (levelSolReal α β a q k - limitSol α β a q) 1
          (bandMeasure d α a)) atTop (𝓝 0)
      ∧ (∀ᵐ ω ∂(bandMeasure d α a), 0 ≤ limitSol α β a q ω)
      ∧ ∫ ω, limitSol α β a q ω ∂(bandMeasure d α a) = 1 :=
  have hUI := uniformIntegrable_levelSolReal q hp hC h
  ⟨ae_tendsto_limitSol hα hβ ha hanti q hq, tendsto_eLpNorm_limitSol hα hβ ha hanti q hq hUI,
    limitSol_nonneg hα hβ ha hanti q hq, integral_limitSol hα hβ ha hanti q hq hUI⟩

end StablePAM

#print axioms StablePAM.martingale_levelSol
#print axioms StablePAM.ae_tendsto_limitSol
#print axioms StablePAM.tendsto_levelSol_of_moment_bound
