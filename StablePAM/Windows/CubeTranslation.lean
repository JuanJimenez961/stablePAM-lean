import StablePAM.Windows.WindowFubini

/-! Translating a cube: the geometric estimate in the proof of Appendix Lemma A.3. -/
open MeasureTheory Set
open scoped symmDiff ENNReal BigOperators
namespace StablePAM
private lemma prod_defect {ι : Type*} [DecidableEq ι] (s : Finset ι) {L : ℝ}
    (hL : 0 ≤ L) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ L) :
    L^s.card - ∏ i ∈ s, b i ≤ L^(s.card-1) * ∑ i ∈ s, (L-b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hp := Finset.card_pos.mpr hs
    have he : L ^ s.card = L * L^(s.card-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
      ring
    have hup : ∏ j ∈ s, b j ≤ L ^ s.card := by
      simpa using Finset.prod_le_prod₀ (s := s) (fun j _ => (hb j).1) (fun j _ => (hb j).2)
    simp only [Finset.card_insert_of_notMem his,Finset.sum_insert his,Finset.prod_insert his,
      Nat.add_sub_cancel,pow_succ]
    calc L ^ s.card * L - b i * ∏ j ∈ s, b j
        = (L-b i) * ∏ j ∈ s, b j + L*(L^s.card-∏ j ∈ s, b j) := by ring
      _ ≤ (L-b i)*L^s.card + L*(L^(s.card-1)*∑ j ∈ s, (L-b j)) :=
        add_le_add (mul_le_mul_of_nonneg_left hup (sub_nonneg.mpr (hb i).2))
          (mul_le_mul_of_nonneg_left ih hL)
      _ = _ := by rw [← mul_assoc L,← he]; ring

/-- The cost of translating the box is bounded by its face areas times the coordinate shifts. -/
theorem cube_translation_bound {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (v : Fin d → ℝ) :
    volume.real (((fun y : Fin d → ℝ => y + v) ⁻¹' Icc (fun _ => -R) (fun _ => R)) ∆
      Icc (fun _ => -R) (fun _ => R)) ≤ 2*(2*R)^(d-1)*∑ i, |v i| := by
  let Q : Set (Fin d → ℝ) := Icc (fun _ => -R) (fun _ => R)
  let A : Set (Fin d → ℝ) := Icc (fun i => -R-v i) (fun i => R-v i)
  have eA : (fun y : Fin d → ℝ => y+v) ⁻¹' Q = A := by
    ext x
    change ((∀ i, -R ≤ x i + v i) ∧ ∀ i, x i + v i ≤ R) ↔
      ((∀ i, -R-v i ≤ x i) ∧ ∀ i, x i ≤ R-v i)
    simp only [sub_le_iff_le_add,le_sub_iff_add_le]
  let b := fun i => max (2*R-|v i|) 0
  have hb (i) : 0 ≤ b i ∧ b i ≤ 2*R :=
    ⟨le_max_right _ _,max_le (sub_le_self _ (abs_nonneg _)) (by positivity)⟩
  have hA : volume.real A = (2*R)^d := by
    unfold A Measure.real
    rw [Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith)]
    simp [show ∀ i, R-v i-(-R-v i) = 2*R from fun _ => by ring]
  have hQ : volume.real Q = (2*R)^d := by
    unfold Q Measure.real
    rw [Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith)]
    simp [show R- -R = 2*R by ring]
  have hi : volume.real (A ∩ Q) = ∏ i, b i := by
    unfold A Q Measure.real
    rw [Icc_inter_Icc,Real.volume_Icc_pi,ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Pi.inf_apply, Pi.sup_apply, ENNReal.toReal_ofReal']
    dsimp only [b]
    rcases le_total 0 (v i) with h | h
    · rw [abs_of_nonneg h,min_eq_left (by linarith),max_eq_right (show -R-v i ≤ -R by linarith)]
      congr 1 <;> ring
    · rw [abs_of_nonpos h,min_eq_right (by linarith),max_eq_left (show -R ≤ -R-v i by linarith)]
      congr 1 <;> ring
  have hAf : volume A ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hQf : volume Q ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have e₁ := measureReal_sdiff_add_inter (μ := volume) (s := A) (t := Q) measurableSet_Icc hAf
  have e₂ := measureReal_sdiff_add_inter (μ := volume) (s := Q) (t := A) measurableSet_Icc hQf
  rw [inter_comm Q A] at e₂
  change volume.real (((fun y => y+v) ⁻¹' Q) ∆ Q) ≤ _
  rw [eA,measureReal_symmDiff_eq measurableSet_Icc measurableSet_Icc hAf hQf]
  have H := prod_defect Finset.univ (L := 2*R) (by positivity) b hb
  simp only [Finset.card_univ,Fintype.card_fin] at H
  have HS : (∑ i, (2*R - b i)) ≤ ∑ i, |v i| := Finset.sum_le_sum fun i _ => by
    have := le_max_left (2*R-|v i|) 0
    dsimp only [b]; linarith
  have H' := H.trans (mul_le_mul_of_nonneg_left HS (pow_nonneg (by positivity) _))
  rw [hA,hi] at e₁
  rw [hQ,hi] at e₂
  linarith

namespace WindowFubini
theorem volume_cube_translation_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (v : Fin d → ℝ) :
    volume (((fun y : Fin d → ℝ => y + v) ⁻¹' Icc (fun _ => -R) (fun _ => R)) ∆
      Icc (fun _ => -R) (fun _ => R)) ≤ ENNReal.ofReal (2*(2*R)^(d-1)*∑ i, |v i|) := by
  have h : volume (((fun y : Fin d → ℝ => y + v) ⁻¹' Icc (fun _ => -R) (fun _ => R)) ∆
      Icc (fun _ => -R) (fun _ => R)) ≠ ⊤ := by
    apply measure_symmDiff_ne_top _ isCompact_Icc.measure_lt_top.ne
    rw [measure_preimage_add_right]
    exact isCompact_Icc.measure_lt_top.ne
  simpa only [Measure.real,ENNReal.ofReal_toReal h] using ENNReal.ofReal_le_ofReal (cube_translation_bound hR v)
end WindowFubini
end StablePAM
