import StablePAM.Blocks.SpatialBlockGeometry

/-! The open cubes used to retain the original noise in the Section 5 block coupling. -/
open Set MeasureTheory
namespace StablePAM

/-- The open cube of side length `b` with lower corner `b • k`. -/
def spatialBlockOpenCell {d : ℕ} (b : ℝ) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  spatialBlockCore b 0 k

lemma measurableSet_spatialBlockOpenCell {d : ℕ} (b : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (spatialBlockOpenCell b k) :=
  measurableSet_spatialBlockCore b 0 k

lemma pairwiseDisjoint_spatialBlockOpenCell {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Pairwise (Function.onFun Disjoint (spatialBlockOpenCell (d := d) b)) := by
  intro i j hij
  exact (pairwiseDisjoint_spatialGridCell hb hij).mono
    (spatialBlockCore_subset_cell b le_rfl i) (spatialBlockCore_subset_cell b le_rfl j)

lemma spatialBlockCore_ball_subset_openCell {d : ℕ} {b L : ℝ} {k : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ spatialBlockCore b L k) (y : Fin d → ℝ)
    (hy : ∀ i, |y i-x i|<L) : y ∈ spatialBlockOpenCell b k := by
  intro i hi
  have h := hx i hi
  have h' := abs_lt.mp (hy i)
  change b*(k i:ℝ)+L < x i ∧ x i < b*((k i:ℝ)+1)-L at h
  change b*(k i:ℝ)+0 < y i ∧ y i < b*((k i:ℝ)+1)-0
  constructor <;> linarith

/-- Exactly the indices of cores intersecting the observation window. -/
noncomputable def spatialOccupiedBlocks (d : ℕ) (R b L : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact (spatialBlockIndices d R b).filter fun k =>
    (spatialBlockWindow d R ∩ spatialBlockCore b L k).Nonempty

lemma mem_spatialOccupiedBlocks {d : ℕ} {R b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L)
    (k : Fin d → ℤ) : k ∈ spatialOccupiedBlocks d R b L ↔
      (spatialBlockWindow d R ∩ spatialBlockCore b L k).Nonempty := by
  classical
  rw [spatialOccupiedBlocks, Finset.mem_filter, and_iff_right_of_imp]
  rintro ⟨x, hx, hc⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (spatialBlockWindow_subset_cells d R hb hx)
  have hk := (spatialGridCell_index hb x k).mp (spatialBlockCore_subset_cell b hL k hc)
  rwa [← hk, (spatialGridCell_index hb x j).mp hxj]

end StablePAM
