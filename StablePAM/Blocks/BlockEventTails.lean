import StablePAM.Blocks.IndependentArrayTails
import StablePAM.Blocks.SpatialBlockCounting
import Mathlib.Probability.Independence.Basic

/-! Bonferroni estimates for good two-atom cells in the independent-block argument. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace StablePAM

/-- Bonferroni with independent dominating events. The good events can have arbitrary
mutual dependence. Only the larger, unqualified cell events are pairwise independent. -/
theorem good_cell_union_lower {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (A B : ι → Set Ω) (hm : ∀ i ∈ s, MeasurableSet (A i))
    (hsub : ∀ i ∈ s, A i ⊆ B i) (hind : ∀ i ∈ s, ∀ j ∈ s, i≠j → IndepSet (B i) (B j) P) :
    (∑ i ∈ s, P.real (A i)) - (∑ i ∈ s, P.real (B i))^2/2 ≤ P.real (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let U := ⋃ j ∈ s, A j
    have hs (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hU : MeasurableSet U := s.measurableSet_biUnion fun j hj => hm j (hs j hj)
    have hab : A i ∩ U ⊆ ⋃ j ∈ s, B i ∩ B j := by
      rintro ω ⟨hai,hu⟩; obtain ⟨j,hj,haj⟩ := mem_iUnion₂.mp hu
      exact mem_iUnion₂.mpr ⟨j,hj,hsub i (Finset.mem_insert_self _ _) hai,hsub j (hs j hj) haj⟩
    have hb : P.real (A i ∩ U) ≤ P.real (B i) * ∑ j ∈ s, P.real (B j) := by
      apply (measureReal_mono (μ := P) hab (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s (fun j => B i ∩ B j)).trans_eq ?_)
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      have H := (hind i (Finset.mem_insert_self _ _) j (hs j hj) (by rintro rfl; contradiction)).measure_inter_eq_mul
      exact (congrArg ENNReal.toReal H).trans (ENNReal.toReal_mul ..)
    specialize ih (fun j hj => hm j (hs j hj)) (fun j hj => hsub j (hs j hj)) (fun j hj k hk => hind j (hs j hj) k (hs k hk))
    change _ ≤ P.real U at ih
    have he := measureReal_union_add_inter₀ (μ := P) (s := A i) hU.nullMeasurableSet (measure_ne_top _ _) (measure_ne_top _ _)
    simp only [Finset.sum_insert hi,Finset.set_biUnion_insert]
    change _ ≤ P.real (A i ∪ U)
    nlinarith [sq_nonneg (P.real (B i))]

/-- One-block lower bound in the notation of the pair counting argument. Each
qualified cell forces the block tail, while raw cells have probability at most `p`. -/
theorem block_tail_lower_of_good_cells {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (A B : ι → Set Ω) {W : Ω → ℝ} {z p θ : ℝ}
    (hm : ∀ i ∈ s, MeasurableSet (A i)) (hsub : ∀ i ∈ s, A i ⊆ B i)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i≠j → IndepSet (B i) (B j) P)
    (hforces : ∀ i ∈ s, A i ⊆ {ω | z < W ω})
    (hlo : ∀ i ∈ s, θ ≤ P.real (A i)) (hhi : ∀ i ∈ s, P.real (B i) ≤ p) :
    (s.card:ℝ)*θ - ((s.card:ℝ)*p)^2/2 ≤ P.real {ω | z < W ω} := by
  have h₁ : (s.card:ℝ)*θ ≤ ∑ i ∈ s, P.real (A i) := by simpa using Finset.sum_le_sum hlo
  have h₂ : (∑ i ∈ s, P.real (B i)) ≤ (s.card:ℝ)*p := by simpa using Finset.sum_le_sum hhi
  have h₃ := mul_self_le_mul_self (Finset.sum_nonneg (fun i _ => measureReal_nonneg (μ := P) (s := B i))) h₂
  have h := good_cell_union_lower s A B hm hsub hind
  apply le_trans _ (measureReal_mono (μ := P) (s₁ := ⋃ i ∈ s, A i) (s₂ := {ω | z < W ω}) (iUnion₂_subset hforces))
  nlinarith

/-- Divergent good-cell first moments, and a vanishing aggregate bound on pair
collisions, force the sum of right-tail probabilities to diverge. -/
theorem tendsto_block_tail_sum_of_good_cells {ι Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {W : ∀ n, ι n → Ω n → ℝ}
    (s : ∀ n, Finset (ι n)) {z : ℝ} {good loss : ∀ n, ι n → ℝ}
    (hbound : ∀ᶠ n in atTop, ∀ k ∈ s n, good n k-loss n k ≤ (P n).real {ω | z<W n k ω})
    (hgood : Tendsto (fun n => ∑ k ∈ s n, good n k) atTop atTop)
    (hloss : Tendsto (fun n => ∑ k ∈ s n, loss n k) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ s n, (P n).real {ω | z < W n k ω}) atTop atTop := by
  apply tendsto_atTop.mpr; intro c
  filter_upwards [hbound, hgood.eventually_ge_atTop (c+1),hloss.eventually_lt_const zero_lt_one] with n h hg hl
  have H := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib] at H; linarith

end StablePAM
