import StablePAM.Corollaries.RectangleTranslation

/-! Gaussian smoothing of a rectangular indicator, with the exact face-area constant. -/
open MeasureTheory Set ENNReal
open scoped symmDiff
namespace StablePAM.SectionFour
open WindowFubini
variable {d : ℕ}
attribute [local irreducible] heat phi

theorem heat_indicator_disagreement (Q : Set (Fin d → ℝ)) (hQ : MeasurableSet Q) {t s : ℝ} (hst : s<t) :
    (∫⁻ y, ENNReal.ofReal |(phi (volume.restrict Q) t s y).toReal-Q.indicator (fun _ => (1:ℝ)) y|) =
      ∫⁻ v, heat (t-s) v 0 * volume (((fun y : Fin d → ℝ => y+v) ⁻¹' Q) ∆ Q) := by
  let k := fun v : Fin d → ℝ => heat (t-s) v 0
  have hk : Measurable k := measurable_heat.comp
    (by fun_prop : Measurable (fun v : Fin d → ℝ => (t-s,v,(0 : Fin d → ℝ))))
  let μ := (volume : Measure (Fin d → ℝ)).withDensity k
  have hu : μ univ = 1 := by
    change volume.withDensity k univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (lintegral_congr (fun v : Fin d → ℝ => heat_comm (t-s) v 0)).trans (heat_lintegral_eq_one (sub_pos.mpr hst) _)
  let : IsProbabilityMeasure μ := ⟨hu⟩
  let D : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    ((fun z => z.1+z.2) ⁻¹' Q) ∆ (Prod.fst ⁻¹' Q)
  have hD : MeasurableSet D := (hQ.preimage (measurable_fst.add measurable_snd)).symmDiff (hQ.preimage measurable_fst)
  let A (y : Fin d → ℝ) := (fun v : Fin d → ℝ => y+v) ⁻¹' Q
  have hA (y) : MeasurableSet (A y) := hQ.preimage (measurable_const.add measurable_id)
  have hφ (y) : phi (volume.restrict Q) t s y = μ (A y) := by
    unfold phi
    change (∫⁻ x in Q, heat (t-s) x y) = _
    rw [← lintegral_indicator hQ, ← lintegral_add_left_eq_self (fun x => Q.indicator (fun x => heat (t-s) x y) x) y,
      show μ (A y) = ∫⁻ v in A y, k v from withDensity_apply _ (hA y),← lintegral_indicator (hA y)]
    apply lintegral_congr
    intro v
    by_cases h : y + v ∈ Q
    · rw [indicator_of_mem h,indicator_of_mem (show v ∈ A y from h)]
      simp [k,heat]
    · rw [indicator_of_notMem h,indicator_of_notMem (show v ∉ A y from h)]
  have e1 (y : Fin d → ℝ) : ENNReal.ofReal |(phi (volume.restrict Q) t s y).toReal - Q.indicator (fun _ => (1:ℝ)) y| =
      ∫⁻ v, D.indicator 1 (y,v) ∂μ := by
    rw [hφ]
    have hprob : μ (A y) ≤ 1 := prob_le_one
    by_cases h : y ∈ Q
    · rw [indicator_of_mem h,abs_of_nonpos (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hprob),neg_sub]
      have eq (v : Fin d → ℝ) : D.indicator 1 (y,v) = (A y)ᶜ.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) v := by
        by_cases hv : y+v ∈ Q <;> simp [D,Set.mem_symmDiff,A,h,hv,Set.indicator]
      simp_rw [eq]
      rw [lintegral_indicator_one (hA y).compl,prob_compl_eq_one_sub (hA y)]
      simp [ENNReal.ofReal_sub,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [indicator_of_notMem h,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have eq (v : Fin d → ℝ) : D.indicator 1 (y,v) = (A y).indicator (fun _ => (1:ℝ≥0∞)) v := by
        by_cases hv : y+v ∈ Q <;> simp [D,Set.mem_symmDiff,A,h,hv,Set.indicator]
      simp_rw [eq]
      exact (lintegral_indicator_one (hA y)).symm
  let B (v : Fin d → ℝ) := ((fun y : Fin d → ℝ => y+v) ⁻¹' Q) ∆ Q
  have hB (v) : MeasurableSet (B v) := (hQ.preimage (measurable_id.add measurable_const)).symmDiff hQ
  have e2 (v) : (∫⁻ y, D.indicator 1 (y,v)) = volume (B v) :=
    lintegral_indicator_one (hB v)
  have hm : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => D.indicator (1 : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞) z) :=
    measurable_one.indicator hD
  have hBvol : Measurable (fun v => volume (B v)) := by
    simp_rw [← e2]
    exact hm.lintegral_prod_left'
  change (∫⁻ y, ENNReal.ofReal |(phi (volume.restrict Q) t s y).toReal - Q.indicator (fun _ => (1:ℝ)) y|) = _
  simp_rw [e1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [e2]
  exact lintegral_withDensity_eq_lintegral_mul _ hk hBvol

noncomputable def rectangleFaces (l u : Fin d → ℝ) := ∑ i, ∏ j ∈ Finset.univ.erase i, (u j-l j)
theorem rectangleFaces_nonneg {l u : Fin d → ℝ} (hl : l ≤ u) : 0 ≤ rectangleFaces l u :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hl j)

/-- Each face contributes the Gaussian first moment in its normal coordinate. -/
theorem rectangle_heat_layer (l u : Fin d → ℝ) (hl : l ≤ u) (hR : 0 < R) {t s : ℝ} (hs : s<t) :
    (∫⁻ y, ENNReal.ofReal |(phi (rectangleMeasure l u R) t s y).toReal -
      (scaledRectangle l u R).indicator (fun _ => (1:ℝ)) y|) ≤
      ENNReal.ofReal ((2*rectangleFaces l u*Real.sqrt (2/Real.pi))*R^(d-1)*Real.sqrt (t-s)) := by
  rw [rectangleMeasure,heat_indicator_disagreement (scaledRectangle l u R) measurableSet_Icc hs]
  let k := fun v : Fin d → ℝ => heat (t-s) v 0
  let F := fun i : Fin d => ∏ j ∈ Finset.univ.erase i,(u j-l j)
  have hF (i) : 0 ≤ F i := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hl j)
  have hk : Measurable k := measurable_heat.comp
    (by fun_prop : Measurable (fun v : Fin d → ℝ => (t-s,v,(0 : Fin d → ℝ))))
  have eF (i : Fin d) : (∏ j ∈ Finset.univ.erase i, (R*u j-R*l j)) = R^(d-1)*F i := by
    simp only [←mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,F]
  let C := 2*R^(d-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htrans (v : Fin d → ℝ) : volume (((fun y : Fin d → ℝ => y+v) ⁻¹' scaledRectangle l u R) ∆ scaledRectangle l u R) ≤
      ENNReal.ofReal (C*∑ i, F i * |v i|) := by
    apply (volume_rect_translation (fun i => R*l i) (fun i => R*u i) (fun i => mul_le_mul_of_nonneg_left (hl i) hR.le) v).trans_eq
    simp_rw [eF]
    congr 1
    dsimp only [C]; rw [mul_assoc]; congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have ee (v : Fin d → ℝ) : k v*ENNReal.ofReal (C*∑ i, F i * |v i|) =
      ENNReal.ofReal C * ∑ i, ENNReal.ofReal (F i)*(k v*ENNReal.ofReal |v i|) := by
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hF i) (abs_nonneg _)),←mul_assoc,mul_comm (k v),mul_assoc,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [ENNReal.ofReal_mul (hF i)]; ac_rfl
  apply (lintegral_mono fun v => mul_le_mul' (le_refl (k v)) (htrans v)).trans_eq
  change (∫⁻ v, k v*ENNReal.ofReal (C*∑ i, F i * |v i|)) = _
  simp_rw [ee]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum (f := fun i (v : Fin d → ℝ) =>
    ENNReal.ofReal (F i)*(k v*ENNReal.ofReal |v i|)) Finset.univ (fun i _ =>
      (hk.mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pi_apply i)))).const_mul _)]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [k,heat_coordinate_abs _ (sub_pos.mpr hs),←Finset.sum_mul,
    ←ENNReal.ofReal_sum_of_nonneg (fun i _ => hF i),←ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => hF i),
    ←ENNReal.ofReal_mul hC]
  congr 1
  dsimp only [C,F,rectangleFaces]; ring

end StablePAM.SectionFour
