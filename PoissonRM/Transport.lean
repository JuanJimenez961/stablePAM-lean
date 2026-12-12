/-
Transport of the Mecke equation and of the law of the random measure.

* `satisfiesMecke_map`: the image of a random measure under a measurable equivalence `e` of
  the space of points satisfies the Mecke equation with the image intensity `μ ∘ e⁻¹`.
* `finitize μ`: an s-finite kernel on the space of measures (for σ-finite `μ`) with
  `finitize μ m = m` whenever `m` is finite on the sets of a fixed partition of finite
  `μ`-measure.  Functionals of a random measure that are measurable for s-finite kernels
  (series over chains of atoms, for instance) become measurable functions on the space of
  measures after composition with `finitize μ`.
* `ae_finitize_eq`: if `N` satisfies the Mecke equation with intensity `μ`, then
  `finitize μ (N ω) = N ω` almost surely.
* `map_comp_eq_of_satisfiesMecke`: for a measurable `Φ` on the space of measures, `Φ(N)` and
  `Φ(N')` have the same law when `N`, `N'` satisfy the Mecke equation with the same σ-finite
  intensity.
-/
import PoissonRM.Uniqueness
import Mathlib.Probability.Kernel.Composition.MapComap

open MeasureTheory ENNReal Set Filter Function
open scoped Topology

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {N : Kernel Ω S} {P : Measure Ω} {μ : Measure S}

/-! ### Image under a measurable equivalence -/

/-- The image of `N` under a measurable equivalence satisfies the Mecke equation with the
image intensity. -/
theorem satisfiesMecke_map (hM : SatisfiesMecke N P μ) (e : S ≃ᵐ S) :
    SatisfiesMecke (N.map e) P (μ.map e) := by
  have hNe : ∀ ω, (N.map e) ω = (N ω).map e := fun ω => Kernel.map_apply N e.measurable ω
  refine ⟨fun F hF1 hF2 => ?_⟩
  have hadd : ∀ (m : Measure S) (x : S),
      (m + Measure.dirac x).map e = m.map e + Measure.dirac (e x) := fun m x => by
    rw [Measure.map_add _ _ e.measurable, Measure.map_dirac' e.measurable]
  have hφ : Measurable fun u : S × Ω => (e u.1, u.2) :=
    (e.measurable.comp measurable_fst).prodMk measurable_snd
  have hG1 : Measurable fun u : S × Ω => F (e u.1) ((N u.2).map e) := by
    have h := hF1.comp hφ
    simp only [Function.comp_def, hNe] at h
    exact h
  have hG2 : Measurable fun u : S × Ω => F (e u.1) ((N u.2 + Measure.dirac u.1).map e) := by
    have h := hF2.comp hφ
    simp only [Function.comp_def, hNe] at h
    simp only [hadd]
    exact h
  have h := hM.mecke (fun x m => F (e x) (m.map e)) hG1 hG2
  simp only [hNe]
  rw [lintegral_map_equiv _ e]
  have e1 : ∀ ω, ∫⁻ p, F p ((N ω).map e) ∂((N ω).map e) = ∫⁻ x, F (e x) ((N ω).map e) ∂(N ω) :=
    fun ω => lintegral_map_equiv _ e
  simp_rw [e1]
  rw [h]
  refine lintegral_congr fun x => lintegral_congr fun ω => ?_
  rw [hadd]

/-! ### The finitization kernel -/

/-- A partition of the space into sets of finite `μ`-measure. -/
noncomputable def finPart (μ : Measure S) [SigmaFinite μ] (n : ℕ) : Set S := disjointed (spanningSets μ) n

lemma measurableSet_finPart (μ : Measure S) [SigmaFinite μ] (n : ℕ) :
    MeasurableSet (finPart μ n) :=
  MeasurableSet.disjointed (measurableSet_spanningSets μ) n

lemma measure_finPart_ne_top (μ : Measure S) [SigmaFinite μ] (n : ℕ) : μ (finPart μ n) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne
    (measure_mono (disjointed_subset _ n))

lemma pairwise_disjoint_finPart (μ : Measure S) [SigmaFinite μ] :
    Pairwise (Disjoint on finPart μ) :=
  disjoint_disjointed _

lemma iUnion_finPart (μ : Measure S) [SigmaFinite μ] : ⋃ n, finPart μ n = univ := by
  simp only [finPart]
  rw [iUnion_disjointed, iUnion_spanningSets]

lemma measurable_restrict_measure {E : Set S} (hE : MeasurableSet E) :
    Measurable fun m : Measure S => m.restrict E :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.restrict_apply hs]
    exact Measure.measurable_coe (hs.inter hE)

/-- The piece `m|_{E_n}` of `m`, kept when `m(E_n) ∈ [j, j+1)`. -/
noncomputable def finPiece (μ : Measure S) [SigmaFinite μ] (n j : ℕ) :
    Kernel (Measure S) S where
  toFun m := if m (finPart μ n) ∈ Ico (j : ℝ≥0∞) (j + 1) then m.restrict (finPart μ n) else 0
  measurable' := Measurable.ite
    ((Measure.measurable_coe (measurableSet_finPart μ n)) measurableSet_Ico)
    (measurable_restrict_measure (measurableSet_finPart μ n)) measurable_const

lemma finPiece_apply (μ : Measure S) [SigmaFinite μ] (n j : ℕ) (m : Measure S) :
    finPiece μ n j m
      = if m (finPart μ n) ∈ Ico (j : ℝ≥0∞) (j + 1) then m.restrict (finPart μ n) else 0 := rfl

instance (μ : Measure S) [SigmaFinite μ] (n j : ℕ) : IsFiniteKernel (finPiece μ n j) := by
  refine ⟨⟨j + 1, by simp, fun m => ?_⟩⟩
  rw [finPiece_apply]
  split_ifs with h
  · rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact h.2.le
  · simp

/-- **Finitization.**  `finitize μ m = Σ_n m|_{E_n}`, where only the pieces with `m(E_n) < ∞`
are kept. -/
noncomputable def finitize (μ : Measure S) [SigmaFinite μ] : Kernel (Measure S) S :=
  Kernel.sum fun nj : ℕ × ℕ => finPiece μ nj.1 nj.2

instance (μ : Measure S) [SigmaFinite μ] : IsSFiniteKernel (finitize μ) := by
  unfold finitize
  infer_instance

lemma tsum_ite_Ico {x : ℝ≥0∞} (hx : x ≠ ∞) (c : ℝ≥0∞) :
    ∑' j : ℕ, (if x ∈ Ico (j : ℝ≥0∞) (j + 1) then c else 0) = c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊x.toReal⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ≥0∞) ≤ x := by
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hn ▸ Nat.floor_le ENNReal.toReal_nonneg)
  have h2 : x < n + 1 := by
    rw [← ENNReal.ofReal_toReal hx]
    have h3 : x.toReal < n + 1 := hn ▸ Nat.lt_floor_add_one x.toReal
    have h4 : ENNReal.ofReal x.toReal < ENNReal.ofReal ((n : ℝ) + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h3
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at h4
    exact h4
  rw [tsum_eq_single n fun j hj => ?_]
  · rw [ite_eq_left ⟨h1, h2⟩]
  · refine ite_eq_right fun hj' => hj ?_
    have a1 : (j : ℝ≥0∞) < n + 1 := lt_of_le_of_lt hj'.1 h2
    have a2 : (n : ℝ≥0∞) < j + 1 := lt_of_le_of_lt h1 hj'.2
    rw [← Nat.cast_add_one, Nat.cast_lt] at a1 a2
    omega

lemma finitize_apply_of_ne_top (μ : Measure S) [SigmaFinite μ] {m : Measure S}
    (hm : ∀ n, m (finPart μ n) ≠ ∞) : finitize μ m = m := by
  ext s hs
  rw [finitize, Kernel.sum_apply, Measure.sum_apply _ hs, tsum_prod']
  have e : ∀ n, ∑' j : ℕ, finPiece μ n j m s = m.restrict (finPart μ n) s := by
    intro n
    have e2 : ∀ j : ℕ, finPiece μ n j m s
        = if m (finPart μ n) ∈ Ico (j : ℝ≥0∞) (j + 1) then m.restrict (finPart μ n) s else 0 := by
      intro j
      rw [finPiece_apply]
      split_ifs <;> simp
    simp_rw [e2]
    exact tsum_ite_Ico (hm n) _
  simp only [] at e ⊢
  simp_rw [e]
  rw [← Measure.sum_apply _ hs, ← Measure.restrict_iUnion (pairwise_disjoint_finPart μ)
    (measurableSet_finPart μ), iUnion_finPart, Measure.restrict_univ]

/-- If `N` satisfies the Mecke equation with σ-finite intensity, then `finitize μ (N ω) = N ω`
almost surely. -/
theorem ae_finitize_eq [IsFiniteMeasure P] [SigmaFinite μ] (hM : SatisfiesMecke N P μ) :
    ∀ᵐ ω ∂P, finitize μ (N ω) = N ω := by
  have h : ∀ᵐ ω ∂P, ∀ n, N ω (finPart μ n) < ∞ := ae_all_iff.mpr fun n =>
    ae_count_lt_top hM (measurableSet_finPart μ n) (measure_finPart_ne_top μ n)
  filter_upwards [h] with ω hω
  exact finitize_apply_of_ne_top μ fun n => (hω n).ne

/-- **Equality in law of functionals.**  Let `N`, `N'` satisfy the Mecke equation with the same
σ-finite intensity `μ`, and let `Φ` be measurable on the space of measures.  Then `Φ(N)` and
`Φ(N')` have the same law.  A functional defined through an s-finite kernel is made
measurable by composing it with `finitize μ`, which does not change it almost surely
(`ae_finitize_eq`). -/
theorem map_comp_eq_of_satisfiesMecke [SigmaFinite μ] {Ω' : Type*} [MeasurableSpace Ω']
    {N' : Kernel Ω' S} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hM : SatisfiesMecke N P μ) (hM' : SatisfiesMecke N' P' μ) {E : Type*} [MeasurableSpace E]
    {Φ : Measure S → E} (hΦ : Measurable Φ) :
    P.map (fun ω => Φ (N ω)) = P'.map (fun ω => Φ (N' ω)) := by
  have h := map_eq_of_satisfiesMecke hM hM'
  have e1 : (fun ω => Φ (N ω)) = Φ ∘ fun ω => N ω := rfl
  have e2 : (fun ω => Φ (N' ω)) = Φ ∘ fun ω => N' ω := rfl
  rw [e1, e2, ← Measure.map_map hΦ N.measurable, ← Measure.map_map hΦ N'.measurable, h]

end ProbabilityTheory

#print axioms ProbabilityTheory.satisfiesMecke_map
#print axioms ProbabilityTheory.ae_finitize_eq
#print axioms ProbabilityTheory.map_comp_eq_of_satisfiesMecke
