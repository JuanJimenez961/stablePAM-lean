import StablePAM.Blocks.LocalizationGrid
import Mathlib.MeasureTheory.Measure.Real

/-! The interior-block grid, the corridor outside the block interiors, and its volume. -/
open Set MeasureTheory
namespace StablePAM

def spatialBlockWindow (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) := Icc (fun _ => -R) (fun _ => R)

def spatialBlockCore {d : ℕ} (b L : ℝ) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi (fun i => Ioo (b*k i+L) (b*(k i+1)-L))

noncomputable def spatialBlockIndices (d : ℕ) (R b : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc ⌊-R/b⌋ ⌊R/b⌋

def spatialBlockCorridor (d : ℕ) (R b L : ℝ) : Set (Fin d → ℝ) :=
  spatialBlockWindow d R \ ⋃ k ∈ spatialBlockIndices d R b, spatialBlockCore b L k

lemma measurableSet_spatialBlockCore {d : ℕ} (b L : ℝ) (k : Fin d → ℤ) : MeasurableSet (spatialBlockCore b L k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma measurableSet_spatialBlockCorridor (d : ℕ) (R b L : ℝ) : MeasurableSet (spatialBlockCorridor d R b L) :=
  measurableSet_Icc.diff ((spatialBlockIndices d R b).measurableSet_biUnion fun k _ => measurableSet_spatialBlockCore b L k)

lemma isBounded_spatialBlockCorridor (d : ℕ) (R b L : ℝ) : Bornology.IsBounded (spatialBlockCorridor d R b L) :=
  isCompact_Icc.isBounded.subset sdiff_subset

lemma spatialBlockCore_subset_cell {d : ℕ} (b : ℝ) {L : ℝ} (hL : 0 ≤ L) (k : Fin d → ℤ) :
    spatialBlockCore b L k ⊆ spatialGridCell b k := by
  intro x hx i hi; have h := hx i hi
  change b*(k i:ℝ)+L < x i ∧ x i < b*((k i:ℝ)+1)-L at h
  change b*(k i:ℝ) ≤ x i ∧ x i < b*((k i:ℝ)+1); constructor <;> linarith

lemma spatialBlockCore_ball_subset_cell {d : ℕ} {b L : ℝ} {k : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ spatialBlockCore b L k) (y : Fin d → ℝ) (hy : ∀ i, |y i-x i|<L) : y ∈ spatialGridCell b k := by
  intro i hi; have h := hx i hi; have h' := abs_lt.mp (hy i)
  change b*(k i:ℝ)+L < x i ∧ x i < b*((k i:ℝ)+1)-L at h
  change b*(k i:ℝ) ≤ y i ∧ y i < b*((k i:ℝ)+1); constructor <;> linarith

lemma spatialBlockWindow_subset_cells (d : ℕ) (R : ℝ) {b : ℝ} (hb : 0 < b) :
    spatialBlockWindow d R ⊆ ⋃ k ∈ spatialBlockIndices d R b, spatialGridCell b k := by
  intro x hx
  let k i := ⌊x i/b⌋
  apply mem_iUnion₂.mpr ⟨k, Fintype.mem_piFinset.mpr ?_, (spatialGridCell_index hb x k).mpr rfl⟩
  intro i; exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (hx.1 i) hb.le),Int.floor_mono (div_le_div_of_nonneg_right (hx.2 i) hb.le)⟩

lemma card_spatialBlockIndices_le (d : ℕ) {R b : ℝ} (hb : 0 < b) (hbR : b ≤ R) :
    ((spatialBlockIndices d R b).card : ℝ) ≤ (4*R/b)^d := by
  let s := Finset.Icc ⌊-R/b⌋ ⌊R/b⌋
  have hn : ⌊-R/b⌋ ≤ ⌊R/b⌋+1 := by have h := Int.floor_mono (a := -R/b) (b := R/b) (by gcongr; linarith); omega
  have he : (s.card:ℝ) = (⌊R/b⌋:ℤ) + (1:ℝ) - (⌊-R/b⌋:ℤ) := by exact_mod_cast Int.card_Icc_of_le _ _ hn
  have hsmall : (s.card:ℝ) ≤ 4*R/b := by
    rw [he]; have h := Int.lt_floor_add_one (-R/b); have h' := Int.floor_le (R/b)
    have hz := (one_le_div hb).mpr hbR
    rw [neg_div] at h ⊢
    linarith only [h,h',hz, show 4*R/b = 4*(R/b) by ring]
  simpa [spatialBlockIndices,Fintype.card_piFinset,s] using pow_le_pow_left₀ (Nat.cast_nonneg s.card) hsmall d

lemma volume_spatialBlockCore {d : ℕ} {b L : ℝ} (h : 2*L ≤ b) (k : Fin d → ℤ) :
    volume.real (spatialBlockCore b L k) = (b-2*L)^d := by
  change (volume (univ.pi _)).toReal = _
  rw [Real.volume_pi_Ioo_toReal (fun i => by dsimp; linarith only [h, mul_add b (k i : ℝ) 1, mul_one b])]
  simp only [show ∀ i : Fin d, b*((k i:ℝ)+1)-L-(b*(k i:ℝ)+L) = b-2*L by intros; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma volume_spatialBlockShell_le {d : ℕ} {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) (h : 2*L ≤ b) (k : Fin d → ℤ) :
    volume.real (spatialGridCell b k \ spatialBlockCore b L k) ≤ 2*(d:ℝ)*L*b^(d-1) := by
  rw [measureReal_sdiff (spatialBlockCore_subset_cell b hL k) (measurableSet_spatialBlockCore b L k) (by simp [volume_spatialGridCell hb]),volume_spatialBlockCore h]
  rw [show volume.real (spatialGridCell b k) = b^d by simp [Measure.real,volume_spatialGridCell hb,ENNReal.toReal_ofReal (pow_nonneg hb.le d)]]
  have H := (le_abs_self (b^d-(b-2*L)^d)).trans (abs_pow_sub_pow_le b (b-2*L) d)
  rw [abs_of_nonneg hb.le, abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith), abs_of_nonneg (by linarith : 0 ≤ b-(b-2*L))] at H
  exact H.trans_eq (by ring)

/-- Volume of the uncovered set from the independent-block construction in §5.1. -/
theorem volume_spatialBlockCorridor_le {d : ℕ} {R b L : ℝ} (hL : 0 < L) (hLb : 4*L ≤ b) (hbR : b ≤ R) :
    volume.real (spatialBlockCorridor d R b L) ≤ 2*(d:ℝ)*4^d*R^d*L/b := by
  classical
  let s := spatialBlockIndices d R b
  let S (k : Fin d → ℤ) := spatialGridCell b k \ spatialBlockCore b L k
  have hb : 0 < b := by linarith
  have hsub : spatialBlockCorridor d R b L ⊆ ⋃ k ∈ s, S k := by
    intro x hx; obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (spatialBlockWindow_subset_cells d R hb hx.1)
    exact mem_iUnion₂.mpr ⟨k,hk,hxk,fun hc => hx.2 (mem_iUnion₂.mpr ⟨k,hk,hc⟩)⟩
  have hfin (k : Fin d → ℤ) : volume (S k) ≠ ⊤ := ne_top_of_le_ne_top (by simp [volume_spatialGridCell hb]) (measure_mono sdiff_subset)
  calc
    _ ≤ volume.real (⋃ k ∈ s, S k) := measureReal_mono hsub ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun k _ => (hfin k).lt_top)).ne
    _ ≤ ∑ k ∈ s, volume.real (S k) := measureReal_biUnion_finset_le s S
    _ ≤ ∑ _k ∈ s, 2*(d:ℝ)*L*b^(d-1) := Finset.sum_le_sum fun k _ => volume_spatialBlockShell_le hb hL.le (by linarith) k
    _ ≤ (4*R/b)^d*(2*(d:ℝ)*L*b^(d-1)) := by simp only [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_spatialBlockIndices_le d hb hbR) (by positivity)
    _ = _ := by cases d with
                | zero => simp
                | succ d => simp only [Nat.add_one_sub_one,div_pow,mul_pow,pow_succ]; field_simp

end StablePAM
