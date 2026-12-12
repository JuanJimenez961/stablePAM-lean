import StablePAM.Blocks.SpatialBlockGeometry

/-! Counts of complete blocks in the window and buffered, unit-volume cells within each block. -/
open MeasureTheory Set
namespace StablePAM

private noncomputable def interiorIndices (l u : ℝ) := Finset.Icc (⌊l⌋+1) (⌊u⌋-1)

private lemma bounds_interiorIndices {l u : ℝ} (hw : 2 ≤ u-l) :
    u-l-2 ≤ ((interiorIndices l u).card:ℝ) ∧ ((interiorIndices l u).card:ℝ) ≤ u-l := by
  have hlo := Int.floor_le l
  have hup := Int.floor_le u
  have hlo' := Int.lt_floor_add_one l
  have hup' := Int.lt_floor_add_one u
  have h : ⌊l⌋+1 ≤ ⌊u⌋-1+1 := by exact_mod_cast (show (⌊l⌋:ℝ)+1 ≤ (⌊u⌋:ℝ)-1+1 by linarith)
  have he : ((interiorIndices l u).card:ℝ) = (⌊u⌋:ℝ)-1+1-((⌊l⌋:ℝ)+1) := by exact_mod_cast Int.card_Icc_of_le _ _ h
  rw [he]; constructor <;> linarith

/-- A finite family of complete blocks, staying away from both faces of the window. -/
noncomputable def spatialFullBlocks (d : ℕ) (R b : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => interiorIndices (-R/b) (R/b)

/-- Unit cells wholly contained in the twice-buffered interior of block `k`. -/
noncomputable def spatialUnitCells {d : ℕ} (b L : ℝ) (k : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => interiorIndices (b*k i+2*L) (b*((k i:ℝ)+1)-2*L)

lemma spatialFullBlocks_subset_indices (d : ℕ) (R b : ℝ) : spatialFullBlocks d R b ⊆ spatialBlockIndices d R b := by
  intro k hk; apply Fintype.mem_piFinset.mpr; intro i
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i); apply Finset.mem_Icc.mpr; omega

lemma spatialGridCell_subset_window_of_full {d : ℕ} {R b : ℝ} (hb : 0 < b) {k : Fin d → ℤ}
    (hk : k ∈ spatialFullBlocks d R b) : spatialGridCell b k ⊆ spatialBlockWindow d R := by
  intro x hx
  have h (i) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  have hl (i) : -R/b < (k i:ℝ) := (Int.lt_floor_add_one _).trans_le (by exact_mod_cast (h i).1)
  have hu (i) : (k i:ℝ)+1 ≤ R/b := (le_trans (b := (⌊R/b⌋:ℝ)) (by exact_mod_cast (show k i+1 ≤ ⌊R/b⌋ by have := (h i).2; omega)) (Int.floor_le _))
  constructor
  · intro i; have H := (div_lt_iff₀ hb).mp (hl i); have h' := (hx i (mem_univ _)).1; linarith [mul_comm b (k i:ℝ)]
  · intro i; have H := (le_div_iff₀ hb).mp (hu i); have h' := (hx i (mem_univ _)).2; linarith [mul_comm b ((k i:ℝ)+1)]

lemma card_spatialFullBlocks_bounds (d : ℕ) {R b : ℝ} (hb : 0<b) (hbR : b≤R) :
    (2*R/b-2)^d ≤ ((spatialFullBlocks d R b).card:ℝ) ∧ ((spatialFullBlocks d R b).card:ℝ) ≤ (2*R/b)^d := by
  have h : R/b - (-R/b) = 2*R/b := by ring
  have htwo : 2 ≤ R/b-(-R/b) := by rw [h]; rw [le_div_iff₀ hb]; linarith
  have H := bounds_interiorIndices htwo
  rw [h] at H htwo
  simp only [spatialFullBlocks,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow]
  exact ⟨pow_le_pow_left₀ (by linarith) H.1 d,pow_le_pow_left₀ (Nat.cast_nonneg _) H.2 d⟩

lemma spatialUnitCell_subset_bufferedCore {d : ℕ} {b L : ℝ} {k c : Fin d → ℤ}
    (hc : c ∈ spatialUnitCells b L k) : spatialGridCell 1 c ⊆ spatialBlockCore b (2*L) k := by
  intro x hx i _
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc i)
  let l := b*(k i:ℝ)+2*L
  let u := b*((k i:ℝ)+1)-2*L
  change ⌊l⌋+1 ≤ c i ∧ c i ≤ ⌊u⌋-1 at h
  have hl : l < (c i:ℝ) := (Int.lt_floor_add_one _).trans_le (by exact_mod_cast h.1)
  have hu : (c i:ℝ)+1 ≤ u := (le_trans (b := (⌊u⌋:ℝ)) (by exact_mod_cast (show c i+1 ≤ ⌊u⌋ by omega)) (Int.floor_le _))
  have h' := hx i (mem_univ _)
  change 1*(c i:ℝ) ≤ x i ∧ x i < 1*((c i:ℝ)+1) at h'
  change l < x i ∧ x i < u
  constructor <;> linarith

lemma card_spatialUnitCells_bounds {d : ℕ} {b L : ℝ} (hL : 0 ≤ L) (hb : 4*L+2 ≤ b) (k : Fin d → ℤ) :
    (b-4*L-2)^d ≤ ((spatialUnitCells b L k).card:ℝ) ∧ ((spatialUnitCells b L k).card:ℝ) ≤ b^d := by
  let S i := interiorIndices (b*(k i:ℝ)+2*L) (b*((k i:ℝ)+1)-2*L)
  have H (i) : b-4*L-2 ≤ ((S i).card:ℝ) ∧ ((S i).card:ℝ) ≤ b := by
    have e : b*((k i:ℝ)+1)-2*L-(b*(k i:ℝ)+2*L) = b-4*L := by ring
    have h := bounds_interiorIndices (by rw [e]; linarith : 2 ≤ b*((k i:ℝ)+1)-2*L-(b*(k i:ℝ)+2*L))
    rw [e] at h; exact ⟨h.1,h.2.trans (by linarith)⟩
  have he : ((spatialUnitCells b L k).card:ℝ) = ∏ i, ((S i).card:ℝ) := by simp [spatialUnitCells,Fintype.card_piFinset,S]
  rw [he]; constructor
  · simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin d => b-4*L-2) (fun _ _ => by linarith) (fun i _ => (H i).1)
  · simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (S i).card) (fun i _ => (H i).2)

/-- A nonasymptotic lower bound for the total number of admissible unit cells;
normalizing by `(2R)^d` gives the manuscript's asymptotic full-density estimate. -/
theorem sum_spatialUnitCells_lower {d : ℕ} {R b L : ℝ} (hL : 0 ≤ L) (hb : 4*L+2 ≤ b) (hbR : b ≤ R) :
    (2*R/b-2)^d*(b-4*L-2)^d ≤ ∑ k ∈ spatialFullBlocks d R b, ((spatialUnitCells b L k).card:ℝ) := by
  have hid := (card_spatialFullBlocks_bounds d (by linarith : 0<b) hbR).1
  apply (mul_le_mul_of_nonneg_right hid (pow_nonneg (by linarith) _)).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := spatialFullBlocks d R b) (fun k _ => (card_spatialUnitCells_bounds hL hb k).1)

end StablePAM
