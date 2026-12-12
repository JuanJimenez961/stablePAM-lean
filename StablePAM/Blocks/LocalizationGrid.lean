import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Half-open spatial cubes, their open threefold enlargements, and the modulo-three coloring. -/
open Set MeasureTheory
namespace StablePAM

/-- The grid cell of mesh `L` at integer multi-index `j`. -/
def spatialGridCell {d : ℕ} (L : ℝ) (j : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi (fun i => Ico (L * j i) (L * (j i + 1)))

/-- Open threefold enlargement of a grid cell. -/
def spatialGridEnlarged {d : ℕ} (L : ℝ) (j : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi (fun i => Ioo (L * (j i - 1)) (L * (j i + 2)))

def spatialGridColor {d : ℕ} (j : Fin d → ℤ) (i : Fin d) : Fin 3 :=
  ⟨(j i % 3).toNat, by have := Int.emod_lt_of_pos (j i) (by norm_num : (0:ℤ)<3); omega⟩

lemma measurableSet_spatialGridCell {d : ℕ} (L : ℝ) (j : Fin d → ℤ) : MeasurableSet (spatialGridCell L j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma measurableSet_spatialGridEnlarged {d : ℕ} (L : ℝ) (j : Fin d → ℤ) : MeasurableSet (spatialGridEnlarged L j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma volume_spatialGridCell {d : ℕ} {L : ℝ} (hL : 0 < L) (j : Fin d → ℤ) :
    volume (spatialGridCell L j) = ENNReal.ofReal (L^d) := by
  simp [spatialGridCell,Real.volume_pi_Ico,mul_add,← ENNReal.ofReal_pow hL.le]

lemma spatialGridCell_index {d : ℕ} {L : ℝ} (hL : 0 < L) (x : Fin d → ℝ) (j : Fin d → ℤ) :
    x ∈ spatialGridCell L j ↔ (fun i => ⌊x i / L⌋) = j := by
  simp only [spatialGridCell,mem_univ_pi,mem_Ico,funext_iff,Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
  simp [mul_comm L]

lemma pairwiseDisjoint_spatialGridCell {d : ℕ} {L : ℝ} (hL : 0 < L) :
    Pairwise (Function.onFun Disjoint (spatialGridCell (d := d) L)) := by
  intro i j hij
  exact disjoint_left.mpr fun x hx hy => hij (((spatialGridCell_index hL x i).mp hx).symm.trans ((spatialGridCell_index hL x j).mp hy))

lemma disjoint_spatialGridEnlarged_of_color {d : ℕ} {L : ℝ} (hL : 0 < L) {i j : Fin d → ℤ}
    (hc : spatialGridColor i = spatialGridColor j) (hne : i ≠ j) :
    Disjoint (spatialGridEnlarged L i) (spatialGridEnlarged L j) := by
  refine disjoint_left.mpr fun x hx hy => hne (funext fun k => ?_)
  have hi := hx k (mem_univ k)
  have hj := hy k (mem_univ k)
  change L*((i k:ℝ)-1) < x k ∧ x k < L*((i k:ℝ)+2) at hi
  change L*((j k:ℝ)-1) < x k ∧ x k < L*((j k:ℝ)+2) at hj
  have hab := (mul_lt_mul_iff_right₀ hL).mp (hi.1.trans hj.2)
  have hba := (mul_lt_mul_iff_right₀ hL).mp (hj.1.trans hi.2)
  have h₁ : i k - 1 < j k + 2 := by exact_mod_cast hab
  have h₂ : j k - 1 < i k + 2 := by exact_mod_cast hba
  have h₃ := congrArg Fin.val (congrFun hc k)
  change (i k % 3).toNat = (j k % 3).toNat at h₃
  omega

lemma spatialGridEnlarged_contains_ball {d : ℕ} {L : ℝ} {j : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ spatialGridCell L j) (y : Fin d → ℝ) (hy : ∀ i, |y i-x i| < L) : y ∈ spatialGridEnlarged L j := by
  intro i _
  have h := hx i (mem_univ i)
  change L * (j i : ℝ) ≤ x i ∧ x i < L*((j i : ℝ)+1) at h
  have h' := abs_lt.mp (hy i)
  change L*((j i : ℝ)-1) < y i ∧ y i < L*((j i : ℝ)+2)
  constructor <;> nlinarith

/-- Bounded sets meet only finitely many mesh cubes, including in dimension zero. -/
lemma exists_grid_cover {d : ℕ} {L : ℝ} (hL : 0 < L) {E : Set (Fin d → ℝ)} (hE : Bornology.IsBounded E) :
    ∃ s : Finset (Fin d → ℤ), E ⊆ ⋃ j ∈ s, spatialGridCell L j := by
  classical
  obtain ⟨M,hM,hB⟩ := hE.exists_pos_norm_le
  let J := Icc (fun _ : Fin d => ⌊-M/L⌋) (fun _ : Fin d => ⌊M/L⌋)
  have hJ : J.Finite := (Set.Finite.pi (fun _ : Fin d => Set.finite_Icc ⌊-M/L⌋ ⌊M/L⌋)).subset (fun _ hj i _ => ⟨hj.1 i,hj.2 i⟩)
  refine ⟨hJ.toFinset, fun x hx => ?_⟩
  let j (i : Fin d) := ⌊x i/L⌋
  apply mem_iUnion₂.mpr ⟨j, hJ.mem_toFinset.mpr ?_, (spatialGridCell_index hL x j).mpr rfl⟩
  have hi (i : Fin d) : |x i| ≤ M := (norm_le_pi_norm x i).trans (hB x hx)
  exact ⟨fun i => Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hi i)).1 hL.le), fun i => Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hi i)).2 hL.le)⟩

end StablePAM
