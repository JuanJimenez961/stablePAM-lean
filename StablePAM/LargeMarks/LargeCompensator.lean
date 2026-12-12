import StablePAM.Solution.TimeSlice
/-! Integrating a compensator insertion after the last large atom. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [SFinite lam] {ν : Measure ℝ} [SFinite ν]
  (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞)
  (cs : ℝ) (m n : Measure (Atom X)) [SFinite m] [SFinite n]

noncomputable def timeFactor (h : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max t 0)^h / h.factorial)

lemma measurable_timeFactor (h : ℕ) : Measurable (timeFactor h) := by unfold timeFactor; fun_prop

noncomputable def mediumWeight (Z : (ℝ × X) → (ℝ × X) → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (q : ℝ × X) (z : Atom X) :=
  if 0 < z.1 ∧ z.1 < q.1 then w z.2.2 * Z (z.1,z.2.1) q else 0

lemma measurable_mediumWeight {Z : (ℝ × X) → (ℝ × X) → ℝ≥0∞}
    (hZ : Measurable (Function.uncurry Z)) (hw : Measurable w) :
    Measurable fun u : (ℝ × X) × Atom X => mediumWeight Z w u.1 u.2 := by
  unfold mediumWeight
  apply Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)))
  · exact (hw.comp (by fun_prop : Measurable fun u : (ℝ × X) × Atom X => u.2.2.2)).mul
      (hZ.comp (by fun_prop : Measurable fun u : (ℝ × X) × Atom X => ((u.2.1,u.2.2.1),u.1)))
  · exact measurable_const

noncomputable def weightedInsertion (Z : (ℝ × X) → (ℝ × X) → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (M : Measure (Atom X)) (H : ℝ × X → ℝ≥0∞) (h : ℕ) (q : ℝ × X) : ℝ≥0∞ :=
  ∫⁻ z, mediumWeight Z w q z * (timeFactor h z.1 * H (z.1,z.2.1)) ∂M

private lemma insert_comp (Z : (ℝ × X) → (ℝ × X) → ℝ≥0∞) (hZ : Measurable (Function.uncurry Z))
    (hw : Measurable w) {H : ℝ × X → ℝ≥0∞} (hH : Measurable H) (h : ℕ) (q : ℝ × X) :
    weightedInsertion Z w ((volume : Measure ℝ).prod (lam.prod ν)) H h q =
      (∫⁻ z, w z ∂ν) * ∫⁻ s in Ioo 0 q.1, timeFactor h s * ∫⁻ y, Z (s,y) q * H (s,y) ∂lam := by
  let G := fun v : ℝ × X => timeFactor h v.1 * (Z v q * H v)
  have hm : Measurable G := ((measurable_timeFactor h).comp measurable_fst).mul
    ((hZ.comp (measurable_id.prodMk measurable_const)).mul hH)
  unfold weightedInsertion
  rw [← show (∫⁻ z, w z ∂ν) * (∫⁻ s in Ioo 0 q.1, ∫⁻ y, G (s,y) ∂lam) =
      (∫⁻ z, w z ∂ν) * ∫⁻ s in Ioo 0 q.1, timeFactor h s * ∫⁻ y, Z (s,y) q * H (s,y) ∂lam by
    dsimp only [G]
    apply congrArg (_ * ·)
    apply lintegral_congr
    intro s
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_intensity w 0 hw hm q.1]
  apply lintegral_congr
  intro z
  simp only [mediumWeight,G]
  split_ifs <;> first | ac_rfl | simp

private lemma bridge_after_last {Z : (ℝ × X) → (ℝ × X) → ℝ≥0∞} (hZ : Measurable (Function.uncurry Z))
    (hw : Measurable w) {H : ℝ × X → ℝ≥0∞} (hH : Measurable H) {s : ℝ} (q : ℝ × X)
    (hprop : ∀ z : Atom X, 0 < z.1 → z.1 < s →
      ∫⁻ y, Z (s,y) q * Z (z.1,z.2.1) (s,y) ∂lam = Z (z.1,z.2.1) q) :
    (∫⁻ y, Z (s,y) q * (∫⁻ z, mediumWeight Z w (s,y) z * H (z.1,z.2.1) ∂n) ∂lam) =
      ∫⁻ z, linkThrough (fun _ _ _ => 1) (fun _ => 1) 0 q.1 q.2 s z *
        (w z.2.2 * Z (z.1,z.2.1) q * H (z.1,z.2.1)) ∂n := by
  have hz : Measurable fun y : X => Z (s,y) q :=
    hZ.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hW := measurable_mediumWeight w hZ hw
  have hH' : Measurable fun z : Atom X => H (z.1,z.2.1) := hH.comp (by fun_prop)
  have hJ : Measurable fun v : X × Atom X => Z (s,v.1) q * (mediumWeight Z w (s,v.1) v.2 * H (v.2.1,v.2.2.1)) :=
    (hz.comp measurable_fst).mul ((hW.comp (by fun_prop : Measurable fun v : X × Atom X =>
      ((s,v.1),v.2))).mul (hH'.comp measurable_snd))
  have e (y : X) : Z (s,y) q * (∫⁻ z, mediumWeight Z w (s,y) z * H (z.1,z.2.1) ∂n) =
      ∫⁻ z, Z (s,y) q * (mediumWeight Z w (s,y) z * H (z.1,z.2.1)) ∂n :=
    (lintegral_const_mul _ ((hW.comp (measurable_const.prodMk measurable_id)).mul hH')).symm
  simp_rw [e]
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  apply lintegral_congr
  intro z
  by_cases h : 0 < z.1 ∧ z.1 < s
  · have hwz (y : X) : mediumWeight Z w (s,y) z = w z.2.2 * Z (z.1,z.2.1) (s,y) := ite_eq_left h
    have htz : linkThrough (fun _ _ _ => 1) (fun _ => 1) 0 q.1 q.2 s z = 1 := by simp [linkThrough,h]
    simp_rw [hwz,htz,one_mul]
    have hm : Measurable fun y => Z (s,y) q * Z (z.1,z.2.1) (s,y) :=
      hz.mul (hZ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    calc
      _ = ∫⁻ y, (Z (s,y) q * Z (z.1,z.2.1) (s,y)) * (w z.2.2 * H (z.1,z.2.1)) ∂lam :=
        lintegral_congr fun _ => by ac_rfl
      _ = _ := by rw [lintegral_mul_const _ hm,hprop z h.1 h.2]; ac_rfl
  · simp [mediumWeight,linkThrough,h]

private lemma timeFactor_interval (h : ℕ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    (∫⁻ s in Ioo u t, timeFactor h s) + timeFactor (h+1) u = timeFactor (h+1) t := by
  have e := lintegral_Ioo_pow_sub 0 hu hut h
  simp only [sub_zero] at e
  unfold timeFactor
  rw [e,max_eq_left hu,max_eq_left (hu.trans hut),← ENNReal.ofReal_add (by
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu hut _)) (Nat.cast_nonneg _))
    (by positivity)]
  congr 1
  ring

/-- The clock identity for inserting the compensator after the last actual
large atom. It holds pathwise, including infinite positive integral values. -/
theorem weightedInsertion_comp_succ (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (hg : IsHarmonic ρ lam 0 g) (h j : ℕ) (q : ℝ × X) :
    let Z := solK ρ w cs m
    let U := largePositiveTerm ρ w 0 g cs m n
    let c := ∫⁻ z, w z ∂ν
    weightedInsertion Z w ((volume : Measure ℝ).prod (lam.prod ν)) (U (j+1)) h q +
      c * weightedInsertion Z w n (U j) (h+1) q = c*timeFactor (h+1) q.1 * U (j+1) q := by
  let Z := solK ρ w cs m
  let U := largePositiveTerm ρ w 0 g cs m n
  have hZ : Measurable (Function.uncurry Z) := measurable_solK ρ w hρ.measurable hw cs m
  have hU (k : ℕ) : Measurable (U k) := by
    have hE : Measurable fun v : ℝ × X => ENNReal.ofReal (Real.exp (-(cs*(v.1-0)))) := by fun_prop
    exact hE.mul (Measurable.tsum fun i => measurable_chain₂ ρ w 0 g hρ.measurable hw hg.measurable m n i k)
  have hu (v : ℝ × X) : U (j+1) v = ∫⁻ z, mediumWeight Z w v z * U j (z.1,z.2.1) ∂n :=
    largePositiveTerm_succ ρ w 0 m n hρ.measurable hw g hg.measurable cs j v
  let G := fun z : Atom X => w z.2.2 * Z (z.1,z.2.1) q * U j (z.1,z.2.1)
  have hG : Measurable G := ((hw.comp (by fun_prop : Measurable fun z : Atom X => z.2.2)).mul
    (hZ.comp (by fun_prop : Measurable fun z : Atom X => ((z.1,z.2.1),q)))).mul ((hU j).comp (by fun_prop))
  have hbridge : ∀ᵐ s ∂(volume.restrict (Ioo 0 q.1)), (∫⁻ y, Z (s,y) q * U (j+1) (s,y) ∂lam) =
      ∫⁻ z, linkThrough (fun _ _ _ => 1) (fun _ => 1) 0 q.1 q.2 s z * G z ∂n := by
    filter_upwards [ae_restrict_of_ae (ae_time_slice m),ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs ht
    simp_rw [hu]
    apply bridge_after_last w n hZ hw (hU j) q
    intro z hz hzs
    exact sol_propagation_at_null_slice ρ w z.1 (kprof ρ z.1 z.2.1) m hρ hw
      (isHarmonic_kprof ρ hρ z.1 z.2.1) hzs hs cs q ht.2
  change weightedInsertion Z w _ (U (j+1)) h q + _ * weightedInsertion Z w n (U j) (h+1) q = _ * U (j+1) q
  rw [insert_comp w Z hZ hw (hU (j+1)) h q,lintegral_congr_ae (hbridge.mono fun s e => congrArg (timeFactor h s * ·) e),
    lintegral_Ioo_mul_linkThrough (fun _ _ _ => 1) (fun _ => 1) 0 measurable_const measurable_const n hG
      (measurable_timeFactor h) q.1 q.2,← mul_add,hu q,mul_assoc]
  apply congrArg (_ * ·)
  have hW : Measurable (mediumWeight Z w q) := (measurable_mediumWeight w hZ hw).comp (measurable_const.prodMk measurable_id)
  have hH : Measurable fun z : Atom X => U j (z.1,z.2.1) := (hU j).comp (by fun_prop)
  have htime : Measurable fun z : Atom X => ∫⁻ s in Ioo z.1 q.1, timeFactor h s := by
    have e (z : Atom X) : (∫⁻ s in Ioo z.1 q.1, timeFactor h s) =
        ∫⁻ s, (if z.1 < s ∧ s < q.1 then timeFactor h s else 0) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases hs : s ∈ Ioo z.1 q.1
      · rw [indicator_of_mem hs,ite_eq_left (show z.1 < s ∧ s < q.1 from hs)]
      · rw [indicator_of_notMem hs,ite_eq_right (show ¬ (z.1 < s ∧ s < q.1) from hs)]
    simp_rw [e]
    have hm : Measurable fun v : Atom X × ℝ => if v.1.1 < v.2 ∧ v.2 < q.1 then timeFactor h v.2 else 0 :=
      Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)) ((measurable_timeFactor _).comp measurable_snd) measurable_const
    exact hm.lintegral_prod_right'
  have hA : Measurable fun z : Atom X => link (fun _ _ _ => 1) (fun _ => 1) 0 (q.1,q.2) z *
      ((∫⁻ s in Ioo z.1 q.1, timeFactor h s) * G z) :=
    ((measurable_link (fun _ _ _ => 1) (fun _ => 1) 0 measurable_const measurable_const).comp
      (measurable_const.prodMk measurable_id)).mul (htime.mul hG)
  unfold weightedInsertion
  rw [← lintegral_add_left hA,← lintegral_const_mul' (timeFactor (h+1) q.1) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  by_cases hz : 0 < z.1 ∧ z.1 < q.1
  · have ew : mediumWeight Z w q z = w z.2.2 * Z (z.1,z.2.1) q := ite_eq_left hz
    have el : link (fun _ _ _ => 1) (fun _ => 1) 0 (q.1,q.2) z = 1 := by simp [link,hz]
    simp only [ew,el,G,one_mul]
    have hclock := timeFactor_interval h hz.1.le hz.2.le
    rw [← hclock]
    ring
  · simp [mediumWeight,link,hz]

theorem weightedInsertion_comp_zero (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (hg : IsHarmonic ρ lam 0 g) (h : ℕ) (q : ℝ × X) (hq : 0 ≤ q.1) :
    weightedInsertion (solK ρ w cs m) w ((volume : Measure ℝ).prod (lam.prod ν))
      (largePositiveTerm ρ w 0 g cs m n 0) h q = (∫⁻ z, w z ∂ν) * timeFactor (h+1) q.1 *
        largePositiveTerm ρ w 0 g cs m n 0 q := by
  let U := sol ρ w 0 g cs m
  let Z := solK ρ w cs m
  have hZ : Measurable (Function.uncurry Z) := measurable_solK ρ w hρ.measurable hw cs m
  have hU : Measurable U := measurable_sol ρ w 0 g hρ.measurable hw hg.measurable cs m
  have he : largePositiveTerm ρ w 0 g cs m n 0 = U := funext (largePositiveTerm_zero ρ w 0 m n g cs)
  rw [he,insert_comp w Z hZ hw hU]
  have hp : ∀ᵐ s ∂(volume.restrict (Ioo 0 q.1)), ∫⁻ y, Z (s,y) q * U (s,y) ∂lam = U q := by
    filter_upwards [ae_restrict_of_ae (ae_time_slice m),ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs ht
    exact sol_propagation_at_null_slice ρ w 0 g m hρ hw hg ht.1 hs cs q ht.2
  rw [lintegral_congr_ae (hp.mono fun s e => congrArg (timeFactor h s * ·) e),
    lintegral_mul_const _ (measurable_timeFactor h),← mul_assoc]
  have hclock := timeFactor_interval h (u := 0) le_rfl hq
  simpa [timeFactor,Nat.succ_ne_zero] using congrArg (fun v => (∫⁻ z, w z ∂ν)*v*U q) hclock

end StablePAM
