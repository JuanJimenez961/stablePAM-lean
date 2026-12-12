import StablePAM.Blocks.InsertedMass
import StablePAM.Windows.CubeTranslation
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Gaussian boundary-layer estimates for the spatial averaging box. -/
open MeasureTheory Set ENNReal Real
open scoped symmDiff ENNReal
namespace StablePAM.WindowFubini
variable {d : ℕ}

private lemma heat1_even (r x : ℝ) : heat1 r (-x) = heat1 r x := by simp [heat1]

private lemma heat1_int {r : ℝ} (hr : 0 < r) : (∫ x, heat1 r x) = 1 := by
  simpa only [zero_sub,heat1_even] using integral_heat1_sub_left hr 0

private lemma heat1_integrable {r : ℝ} (hr : 0 < r) : Integrable (fun x => heat1 r x) := by
  simpa only [zero_sub,heat1_even] using integrable_heat1_sub_left hr 0

private lemma heat1_abs_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => heat1 r x * |x|) := by
  have hb : 0 < 1/(2*r) := by positivity
  have h := ((integrable_mul_exp_neg_mul_sq hb).abs).const_mul (Real.sqrt (2*Real.pi*r))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [heat1_eq,abs_mul,abs_of_pos (Real.exp_pos _)]
  ring

private lemma heat1_abs_int {r : ℝ} (hr : 0 < r) :
    (∫ x, heat1 r x * |x|) = Real.sqrt (2/Real.pi) * Real.sqrt r := by
  let b := 1 / (2*r)
  have hb : 0 < b := by dsimp [b]; positivity
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hb
  norm_num [Real.Gamma_one] at hi
  have ha := @integral_comp_abs (fun x => x * exp (-b*x^2))
  simp only [sq_abs, neg_mul, hi] at ha
  calc
    _ = ∫ x : ℝ, (Real.sqrt (2*Real.pi*r))⁻¹ * (|x| * exp (-b*x^2)) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [heat1_eq]; dsimp [b]; ring
    _ = (Real.sqrt (2*Real.pi*r))⁻¹ * (2*r) := by
      rw [integral_const_mul,show (∫ x : ℝ, |x| * exp (-b*x^2)) = _ from (by simpa only [neg_mul] using ha),Real.rpow_neg_one]; dsimp [b]; field_simp
    _ = _ := by
      rw [Real.sqrt_div (by norm_num),Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
      field_simp
      ring_nf
      rw [Real.sq_sqrt hr.le,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      ring

/-- The absolute first moment of one coordinate of the heat kernel. -/
theorem heat_coordinate_abs (i : Fin d) {r : ℝ} (hr : 0 < r) :
    (∫⁻ v : Fin d → ℝ, heat r v 0 * ENNReal.ofReal |v i|) =
      ENNReal.ofReal (Real.sqrt (2/Real.pi) * Real.sqrt r) := by
  classical
  let f := fun (j : Fin d) (x : ℝ) => heat1 r x * (if j = i then |x| else 1)
  have hf (j : Fin d) : Integrable (f j) := by
    by_cases e : j = i
    · simpa [f,e] using heat1_abs_integrable hr
    · simpa [f,e] using heat1_integrable hr
  have hp (v : Fin d → ℝ) : ∏ j, f j (v j) = (∏ j, heat1 r (v j)) * |v i| := by
    simp only [f,Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ i)]
  have he (v : Fin d → ℝ) : heat r v 0 * ENNReal.ofReal |v i| = ENNReal.ofReal (∏ j, f j (v j)) := by
    rw [hp, ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => heat1_nonneg r (v j))]
    simp [heat]
  simp_rw [he]
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf)
    (ae_of_all _ fun v => by change 0 ≤ ∏ j, f j (v j); rw [hp]; exact mul_nonneg (Finset.prod_nonneg fun j _ => heat1_nonneg r (v j)) (abs_nonneg _)),
    integral_fintype_prod_eq_prod]
  have hInt (j) : (∫ x, f j x) = if j = i then Real.sqrt (2/Real.pi)*Real.sqrt r else 1 := by
    by_cases e : j = i
    · simp [f,e,heat1_abs_int hr]
    · simp [f,e,heat1_int hr]
  simp [hInt]

attribute [local irreducible] heat phi

private lemma box_heat_disagreement (R : ℝ) {t s : ℝ} (hst : s < t) :
    let Q := Icc (fun _ : Fin d => -R) (fun _ => R)
    (∫⁻ y, ENNReal.ofReal |(phi (boxMeasure d R) t s y).toReal - Q.indicator (fun _ => (1:ℝ)) y|) =
      ∫⁻ v, heat (t-s) v 0 * volume (((fun y : Fin d → ℝ => y+v) ⁻¹' Q) ∆ Q) := by
  let Q := Icc (fun _ : Fin d => -R) (fun _ => R)
  have hQ : MeasurableSet Q := measurableSet_Icc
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
  have hφ (y) : phi (boxMeasure d R) t s y = μ (A y) := by
    unfold phi boxMeasure
    change (∫⁻ x in Q, heat (t-s) x y) = _
    rw [← lintegral_indicator hQ, ← lintegral_add_left_eq_self (fun x => Q.indicator (fun x => heat (t-s) x y) x) y,
      show μ (A y) = ∫⁻ v in A y, k v from withDensity_apply _ (hA y),← lintegral_indicator (hA y)]
    apply lintegral_congr
    intro v
    by_cases h : y + v ∈ Q
    · rw [indicator_of_mem h,indicator_of_mem (show v ∈ A y from h)]
      simp [k,heat]
    · rw [indicator_of_notMem h,indicator_of_notMem (show v ∉ A y from h)]
  have e1 (y : Fin d → ℝ) : ENNReal.ofReal |(phi (boxMeasure d R) t s y).toReal - Q.indicator (fun _ => (1:ℝ)) y| =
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
  change (∫⁻ y, ENNReal.ofReal |(phi (boxMeasure d R) t s y).toReal - Q.indicator (fun _ => (1:ℝ)) y|) = _
  simp_rw [e1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [e2]
  exact lintegral_withDensity_eq_lintegral_mul _ hk hBvol

/-- At a fixed positive heat time, only a layer of order the cube surface
area times the diffusion length contributes to the spatial error. -/
theorem heat_layer (R : ℝ) (hR : 0 < R) {t s : ℝ} (hst : s < t) :
    (∫⁻ y : Fin d → ℝ, ENNReal.ofReal |(phi (boxMeasure d R) t s y).toReal -
      (Icc (fun _ => -R) (fun _ => R)).indicator (fun _ => (1:ℝ)) y|) ≤
      ENNReal.ofReal ((2:ℝ)^d * d * Real.sqrt (2/Real.pi) * R^(d-1) * Real.sqrt (t-s)) := by
  rw [box_heat_disagreement R hst]
  let C := 2*(2*R)^(d-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let k := fun v : Fin d → ℝ => heat (t-s) v 0
  have hk : Measurable k := measurable_heat.comp
    (by fun_prop : Measurable fun v : Fin d → ℝ => (t-s,v,(0 : Fin d → ℝ)))
  have he (v : Fin d → ℝ) : k v * ENNReal.ofReal (C*∑ i, |v i|) =
      ENNReal.ofReal C * ∑ i, (k v * ENNReal.ofReal |v i|) := by
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (v i)),← Finset.mul_sum]
    ac_rfl
  apply (lintegral_mono fun v => mul_le_mul' (le_refl (k v)) (volume_cube_translation_le hR.le v)).trans_eq
  change (∫⁻ v, k v * ENNReal.ofReal (C*∑ i, |v i|)) = _
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum (f := fun (i : Fin d) (v : Fin d → ℝ) => k v * ENNReal.ofReal |v i|) Finset.univ (fun (i : Fin d) _ =>
    hk.mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pi_apply i))))]
  simp only [k,heat_coordinate_abs _ (sub_pos.mpr hst),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast d,← ENNReal.ofReal_mul (Nat.cast_nonneg d),← ENNReal.ofReal_mul hC]
  congr 1
  dsimp only [C]
  cases d with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one,pow_succ,mul_pow]; ring

private lemma time_sqrt_layer {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.sqrt (t-s))) = ENNReal.ofReal ((2/3:ℝ)*t^(3/2:ℝ)) := by
  have hc : Continuous fun s : ℝ => Real.sqrt (t-s) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun s => Real.sqrt_nonneg _),← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left Real.sqrt]
  simp only [sub_self,sub_zero]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
  congr 1
  norm_num
  ring

/-- Appendix Lemma A.3, with the exact manuscript constant. The time integral
is over the support (0,t) of the two spacetime fields. -/
theorem boundary_layer (R : ℝ) (hR : 0 < R) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) :
    (∫⁻ s in Ioo 0 t, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal
      (|(phi (boxMeasure d R) t s y).toReal -
        (Icc (fun _ => -R) (fun _ => R)).indicator (fun _ => (1:ℝ)) y| ^ α)) ≤
      ENNReal.ofReal ((2:ℝ)^(d+1) * d / 3 * Real.sqrt (2/Real.pi) * R^(d-1) * t^(3/2:ℝ)) := by
  let C := (2:ℝ)^d * d * Real.sqrt (2/Real.pi) * R^(d-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply le_trans (b := ∫⁻ s in Ioo 0 t, ENNReal.ofReal (C * Real.sqrt (t-s)))
  · apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    apply le_trans _ (heat_layer R hR hs.2)
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_self_of_le_one (abs_nonneg _) _ hα
    have hφ : (phi (boxMeasure d R) t s y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (StablePAM.SectionFour.phi_box_le_one R hs.2 y)
    have hnn := ENNReal.toReal_nonneg (a := phi (boxMeasure d R) t s y)
    by_cases hy : y ∈ Icc (fun _ : Fin d => -R) (fun _ => R)
    · rw [indicator_of_mem hy,abs_le]; constructor <;> linarith
    · simpa [indicator_of_notMem hy,abs_of_nonneg hnn] using hφ
  · simp_rw [ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,time_sqrt_layer ht,← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- The same estimate with the time-supported window field Φ_R and the
indicator of the spacetime cylinder (0,t) × [-R,R]^d, integrated on all time. -/
theorem boundary_layer_full (R : ℝ) (hR : 0 < R) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) :
    let I := Ioo 0 t
    let Q := Icc (fun _ : Fin d => -R) (fun _ => R)
    (∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal
      (|I.indicator (fun r => (phi (boxMeasure d R) t r y).toReal) s -
        (I ×ˢ Q).indicator (fun _ => (1:ℝ)) (s,y)| ^ α)) ≤
      ENNReal.ofReal ((2:ℝ)^(d+1) * d / 3 * Real.sqrt (2/Real.pi) * R^(d-1) * t^(3/2:ℝ)) := by
  let I := Ioo 0 t
  let Q := Icc (fun _ : Fin d => -R) (fun _ => R)
  let F (s : ℝ) := ∫⁻ y : Fin d → ℝ, ENNReal.ofReal
    (|(phi (boxMeasure d R) t s y).toReal - Q.indicator (fun _ => (1:ℝ)) y| ^ α)
  apply le_trans _ (boundary_layer (d := d) R hR ht hα)
  change _ ≤ ∫⁻ s in I, F s
  rw [← lintegral_indicator (show MeasurableSet I from measurableSet_Ioo)]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ I
  · rw [indicator_of_mem hs]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Q <;> simp [I,Q] at hs hy ⊢ <;> simp [*,Set.indicator]
  · have hα0 : α ≠ 0 := (zero_lt_one.trans_le hα).ne'
    have he (y : Fin d → ℝ) : (s,y) ∉ I ×ˢ Q := fun h => hs h.1
    change (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|I.indicator (fun r => (phi (boxMeasure d R) t r y).toReal) s -
      (I ×ˢ Q).indicator (fun _ => (1:ℝ)) (s,y)| ^ α)) ≤ _
    simp [indicator_of_notMem hs,indicator_of_notMem (he _),hα0]

end StablePAM.WindowFubini
