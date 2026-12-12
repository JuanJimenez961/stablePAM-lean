import StablePAM.Corollaries.RectangleWindow

/-! The symmetric-difference estimate for arbitrary rectangles, with the individual face areas. -/
open Set MeasureTheory
open scoped symmDiff ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ}

private theorem rect_prod_defect {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ a i) :
    ∏ i ∈ s,a i - ∏ i ∈ s,b i ≤ ∑ i ∈ s, (a i-b i)* ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi : 0 ≤ a i := (hb i).trans (hab i)
    have hp := Finset.prod_le_prod₀ (s := s) (fun j _ => hb j) (fun j _ => hab j)
    simp only [Finset.prod_insert his,Finset.sum_insert his,Finset.erase_insert his]
    calc
      _ = (a i-b i) * (∏ j ∈ s,b j) + a i*((∏ j ∈ s,a j)-∏ j ∈ s,b j) := by ring
      _ ≤ (a i-b i)*(∏ j ∈ s,a j) + a i*(∑ k ∈ s,(a k-b k)*∏ j ∈ s.erase k,a j) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hab i))) (mul_le_mul_of_nonneg_left ih hi)
      _ = _ := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro k hk
        have hn : k ≠ i := fun h => his (h ▸ hk)
        rw [Finset.erase_insert_of_ne hn.symm,Finset.prod_insert (fun hh => his (Finset.mem_of_mem_erase hh))]
        ring

theorem rectangle_translation (l u : Fin d → ℝ) (hl : l ≤ u) (v : Fin d → ℝ) :
    volume.real (((fun y : Fin d → ℝ => y+v) ⁻¹' Icc l u) ∆ Icc l u) ≤
      2*∑ i, |v i| *∏ j ∈ Finset.univ.erase i, (u j-l j) := by
  let Q := Icc l u
  let A := Icc (fun i => l i-v i) (fun i => u i-v i)
  let L := fun i => u i-l i
  let b := fun i => max (L i-|v i|) 0
  have eA : (fun y : Fin d → ℝ => y+v) ⁻¹' Q = A := by
    ext x
    change ((∀ i, l i ≤ x i + v i) ∧ ∀ i, x i + v i ≤ u i) ↔
      ((∀ i, l i-v i ≤ x i) ∧ ∀ i, x i ≤ u i-v i)
    simp only [sub_le_iff_le_add,le_sub_iff_add_le]
  have hL (i) : 0 ≤ L i := sub_nonneg.mpr (hl i)
  have hb (i) : 0 ≤ b i := le_max_right _ _
  have hba (i) : b i ≤ L i := max_le (sub_le_self _ (abs_nonneg _)) (hL i)
  have hA : volume.real A = ∏ i, L i := by
    unfold A Measure.real
    rw [Real.volume_Icc_pi_toReal (fun i => sub_le_sub_right (hl i) _)]
    simp [L]
  have hQ : volume.real Q = ∏ i, L i := Real.volume_Icc_pi_toReal hl
  have hi : volume.real (A ∩ Q) = ∏ i, b i := by
    unfold A Q Measure.real
    rw [Icc_inter_Icc,Real.volume_Icc_pi,ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Pi.inf_apply,Pi.sup_apply,ENNReal.toReal_ofReal']
    dsimp only [b,L]
    rcases le_total 0 (v i) with h | h
    · rw [abs_of_nonneg h,min_eq_left (by linarith),max_eq_right (show l i-v i ≤ l i by linarith)]
      congr 1 <;> ring
    · rw [abs_of_nonpos h,min_eq_right (by linarith),max_eq_left (show l i ≤ l i-v i by linarith)]
      congr 1 <;> ring
  have hAf : volume A ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hQf : volume Q ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have e₁ := measureReal_sdiff_add_inter (μ := volume) (s := A) (t := Q) measurableSet_Icc hAf
  have e₂ := measureReal_sdiff_add_inter (μ := volume) (s := Q) (t := A) measurableSet_Icc hQf
  rw [inter_comm Q A] at e₂
  change volume.real (((fun y => y+v) ⁻¹' Q) ∆ Q) ≤ _
  rw [eA,measureReal_symmDiff_eq measurableSet_Icc measurableSet_Icc hAf hQf]
  have H := rect_prod_defect Finset.univ L b hb hba
  have HS : (∑ i, (L i-b i)*∏ j ∈ Finset.univ.erase i,L j) ≤
      ∑ i, |v i| *∏ j ∈ Finset.univ.erase i,L j := by
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => hL j)
    have := le_max_left (L i-|v i|) 0
    dsimp only [b]; linarith
  rw [hA,hi] at e₁
  rw [hQ,hi] at e₂
  change _ ≤ 2*∑ i, |v i| *∏ j ∈ Finset.univ.erase i,L j
  linarith only [e₁,e₂,H,HS]

theorem volume_rect_translation (l u : Fin d → ℝ) (hl : l ≤ u) (v : Fin d → ℝ) :
    volume (((fun y : Fin d → ℝ => y+v) ⁻¹' Icc l u) ∆ Icc l u) ≤
      ENNReal.ofReal (2*∑ i, |v i| *∏ j ∈ Finset.univ.erase i, (u j-l j)) := by
  have h : volume (((fun y : Fin d → ℝ => y+v) ⁻¹' Icc l u) ∆ Icc l u) ≠ ⊤ := by
    apply measure_symmDiff_ne_top _ isCompact_Icc.measure_lt_top.ne
    rw [measure_preimage_add_right]; exact isCompact_Icc.measure_lt_top.ne
  simpa only [Measure.real,ENNReal.ofReal_toReal h] using ENNReal.ofReal_le_ofReal (rectangle_translation l u hl v)

end StablePAM.SectionFour
