/-
A version of the solution that is a predictable functional of the configuration.

* `finitize_add_dirac`: `finitize μ (m + δ_x) = finitize μ m + D` with `D = 0` or `D = δ_x`.
* `cutVer α β a m q = u_{(a,∞)}(q)` evaluated at `finitize (intensity d α) m`.  It is jointly
  measurable in `(q, m)` (for the Giry σ-algebra) and predictable: an atom at a time `≥ q.1`
  does not change it (`cutVer_add_dirac`).  Almost surely `cutVer α β a (N ω) = u_{(a,∞)}(N ω)`.
* `uStar α β m q = liminf_k cutVer α β (1/(k+1)) m q` (as a real number).  Jointly measurable,
  predictable, and `uStar α β (N ω) q = u(q)(ω)` almost surely (`ae_uStar_eq`), for every
  `q` with `q.1 ≥ 0`.  This is the predictable version of the solution `u` of Theorem 2.4.
-/
import StablePAM.Moments.Conditional
import StablePAM.Solution.CompensatedExt
import StablePAM.Solution.Stationary

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

section Finitize

variable {S : Type*} [MeasurableSpace S]

lemma tsum_finPiece_apply (μ : Measure S) [SigmaFinite μ] (m : Measure S) (n : ℕ) {s : Set S}
    (_hs : MeasurableSet s) :
    ∑' j : ℕ, finPiece μ n j m s
      = if m (finPart μ n) = ∞ then 0 else m.restrict (finPart μ n) s := by
  have e2 : ∀ j : ℕ, finPiece μ n j m s
      = if m (finPart μ n) ∈ Ico (j : ℝ≥0∞) (j + 1) then m.restrict (finPart μ n) s else 0 := by
    intro j
    rw [finPiece_apply]
    split_ifs <;> simp
  simp_rw [e2]
  by_cases h : m (finPart μ n) = ∞
  · rw [ite_eq_left h]
    refine tsum_eq_zero_iff.mpr fun j => ite_eq_right fun hj => ?_
    rw [h] at hj
    exact absurd hj.2 (not_lt.mpr le_top)
  · rw [ite_eq_right h]
    exact tsum_ite_Ico h _

lemma finitize_apply' (μ : Measure S) [SigmaFinite μ] (m : Measure S) {s : Set S}
    (hs : MeasurableSet s) :
    finitize μ m s = ∑' n, if m (finPart μ n) = ∞ then 0 else m.restrict (finPart μ n) s := by
  rw [finitize, Kernel.sum_apply, Measure.sum_apply _ hs, tsum_prod']
  exact tsum_congr fun n => tsum_finPiece_apply μ m n hs

/-- Adding an atom to a configuration adds `0` or that atom to its finitization. -/
theorem finitize_add_dirac (μ : Measure S) [SigmaFinite μ] (m : Measure S) (x : S) :
    ∃ D : Measure S, (D = 0 ∨ D = Measure.dirac x)
      ∧ finitize μ (m + Measure.dirac x) = finitize μ m + D := by
  have hx : x ∈ ⋃ n, finPart μ n := by rw [iUnion_finPart]; trivial
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
  refine ⟨if m (finPart μ n₀) = ∞ then 0 else Measure.dirac x, ?_, ?_⟩
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htop : ∀ n, (m + Measure.dirac x) (finPart μ n) = ∞ ↔ m (finPart μ n) = ∞ := by
    intro n
    rw [add_apply, ENNReal.add_eq_top]
    have : Measure.dirac x (finPart μ n) ≠ ∞ := measure_ne_top _ _
    tauto
  ext s hs
  rw [finitize_apply' μ _ hs, add_apply, finitize_apply' μ _ hs]
  simp_rw [htop, Measure.restrict_add, add_apply]
  have e : ∀ n, (if m (finPart μ n) = ∞ then 0
        else m.restrict (finPart μ n) s + (Measure.dirac x).restrict (finPart μ n) s)
      = (if m (finPart μ n) = ∞ then 0 else m.restrict (finPart μ n) s)
        + (if m (finPart μ n) = ∞ then 0 else (Measure.dirac x).restrict (finPart μ n) s) := by
    intro n
    split_ifs <;> simp
  simp_rw [e]
  rw [tsum_add]
  congr 1
  rw [tsum_eq_single n₀]
  · by_cases h : m (finPart μ n₀) = ∞
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Measure.restrict_apply hs,
        Measure.dirac_apply' _ (hs.inter (measurableSet_finPart μ n₀)),
        Measure.dirac_apply' _ hs]
      by_cases hxs : x ∈ s
      · rw [indicator_of_mem hxs, indicator_of_mem (show x ∈ s ∩ finPart μ n₀ from ⟨hxs, hn₀⟩)]
      · rw [indicator_of_notMem hxs,
          indicator_of_notMem (show x ∉ s ∩ finPart μ n₀ from fun h => hxs h.1)]
  · intro n hn
    have hxn : x ∉ finPart μ n := fun h =>
      Set.disjoint_left.mp (pairwise_disjoint_finPart μ hn) h hn₀
    split_ifs
    · rfl
    · rw [Measure.restrict_apply hs,
        Measure.dirac_apply' _ (hs.inter (measurableSet_finPart μ n)),
        indicator_of_notMem (show x ∉ s ∩ finPart μ n from fun h => hxn h.2)]

end Finitize

variable {d : ℕ}

/-- `u_{(a,∞)}(q)` at the finitized configuration. -/
noncomputable def cutVer (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) :
    ℝ≥0∞ :=
  cutoffSolTop α β a (finitize (intensity d α) m) q

/-- The predictable version of `u(q)`: `liminf_k u_{(1/(k+1),∞)}(q)` at the finitized
configuration. -/
noncomputable def uStar (α β : ℝ) (m : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) : ℝ :=
  (liminf (fun k => cutVer α β (invLevel k) m q) atTop).toReal

lemma measurable_cutVer (α β a : ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Measure (Atom (Fin d → ℝ)) =>
      cutVer α β a u.2 u.1 :=
  measurable_cutoffSolTop (N := finitize (intensity d α)) (α := α) (β := β) (a := a)

lemma measurable_uStar (α β : ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Measure (Atom (Fin d → ℝ)) => uStar α β u.2 u.1 :=
  (Measurable.liminf fun k => measurable_cutVer α β (invLevel k)).ennreal_toReal

/-- An atom at a time `≥ q.1` does not change `cutVer α β a · q`. -/
lemma cutVer_add_dirac (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ))) {x : Atom (Fin d → ℝ)}
    {q : ℝ × (Fin d → ℝ)} (h : q.1 ≤ x.1) :
    cutVer α β a (m + Measure.dirac x) q = cutVer α β a m q := by
  obtain ⟨D, hD, e⟩ := finitize_add_dirac (intensity d α) m x
  unfold cutVer
  rw [e]
  rcases hD with hD | hD
  · rw [hD, add_zero]
  · rw [hD]
    exact sol_add_dirac heat (weightTop β a) 0 (fun _ => 1) _ _ x q h

lemma uStar_add_dirac (α β : ℝ) (m : Measure (Atom (Fin d → ℝ))) {x : Atom (Fin d → ℝ)}
    {q : ℝ × (Fin d → ℝ)} (h : q.1 ≤ x.1) :
    uStar α β (m + Measure.dirac x) q = uStar α β m q := by
  unfold uStar
  simp_rw [cutVer_add_dirac α β _ m h]

lemma uStar_nonneg (α β : ℝ) (m : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) :
    0 ≤ uStar α β m q := ENNReal.toReal_nonneg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

omit [IsSFiniteKernel N] in
/-- Almost surely `cutVer α β a (N ω) = u_{(a,∞)}`, at every point. -/
lemma ae_cutVer_eq (hM : SatisfiesMecke N P (intensity d α)) :
    ∀ᵐ ω ∂P, ∀ a q, cutVer α β a (N ω) q = cutoffSolTop α β a (N ω) q := by
  filter_upwards [ae_finitize_eq hM] with ω hω
  intro a q
  unfold cutVer
  rw [hω]

/-- **The predictable version.**  `uStar α β (N ω) q = u(q)(ω)` almost surely, `q.1 ≥ 0`. -/
theorem ae_uStar_eq (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, uStar α β (N ω) q = solLimit N α β P q ω := by
  have hfin : ∀ᵐ ω ∂P, ∀ k, seqSol N α β invLevel q k ω < ∞ :=
    ae_all_iff.mpr fun k => ae_seqSol_lt_top hM hα hβ invLevel_pos hq k
  filter_upwards [ae_cutVer_eq (β := β) hM, hfin,
    ae_tendsto_seqLimit (N := N) (P := P) (b := invLevel) (q := q) hM hα hβ invLevel_pos
      invLevel_anti hq,
    seqLimit_nonneg (N := N) (P := P) (b := invLevel) (q := q) hM hα hβ invLevel_pos
      invLevel_anti hq] with ω h1 h2 h3 h4
  have e : ∀ k, cutVer α β (invLevel k) (N ω) q
      = ENNReal.ofReal (seqSolReal N α β invLevel q k ω) := fun k => by
    rw [h1, seqSolReal, ENNReal.ofReal_toReal (h2 k).ne]
    rfl
  have h5 : Tendsto (fun k => cutVer α β (invLevel k) (N ω) q) atTop
      (𝓝 (ENNReal.ofReal (solLimit N α β P q ω))) := by
    simp_rw [e]
    exact (ENNReal.continuous_ofReal.tendsto _).comp h3
  unfold uStar
  rw [h5.liminf_eq]
  exact ENNReal.toReal_ofReal h4

attribute [irreducible] cutVer uStar

end StablePAM
