import StablePAM.Moments.CriticalCentered
import StablePAM.Moments.SmallMarkBounds
import StablePAM.LargeMarks.LargeMarkScaling

/-! Critical moments for independently chosen small- and large-band couplings. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α a b p T : ℝ}

theorem critical_two_band_uniform (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) {cs cl : ℝ} (hcs : 0 ≤ cs) (hcl : 0 ≤ cl)
    (hsMass : ∫⁻ z in Ioc a 1, W z ∂levyMeasure α = ENNReal.ofReal cs)
    (hlMass : ∫⁻ z in Ioc 1 b, W z ∂levyMeasure α = ENNReal.ofReal cl)
    (hsp : ∫⁻ z in Ioc a 1, W z^p ∂levyMeasure α ≤ ENNReal.ofReal (α/(p-α)))
    (hlα : ∫⁻ z in Ioc 1 b, W z^α ∂levyMeasure α ≤ ENNReal.ofReal 1)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    ∫⁻ ω, sol heat W 0 (fun _ => 1) (cs+cl)
      ((N ω).restrict (markSet (Ioc a 1)) + (N ω).restrict (markSet (Ioc 1 b))) q ^ α ∂P ≤
      ENNReal.ofReal (4 * Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1 * T)) := by
  let ν := levyMeasure α
  let A := markSet (X := Fin d → ℝ) (Ioc a 1)
  let B := markSet (X := Fin d → ℝ) (Ioc 1 b)
  let κ := ∫⁻ z in Ioc 1 b, W z ^ (1 + (α-1)) ∂ν
  have hα0 := zero_lt_one.trans hα
  have hκ : κ ≤ ENNReal.ofReal 1 := by
    change (∫⁻ z in Ioc 1 b, W z ^ (1+(α-1)) ∂ν) ≤ _
    rw [show 1+(α-1)=α by ring]
    exact hlα
  have hs : (∫⁻ z in Ioc a 1, W z ^ (1+(p-1)) ∂ν) ≤ ENNReal.ofReal (α/(p-α)) := by
    simpa only [show 1+(p-1)=p by ring] using hsp
  have hA : MeasurableSet A := measurableSet_markSet measurableSet_Ioc
  have hMs := satisfiesMecke_restrict hM hA
  change SatisfiesMecke _ _ ((intensity d α).restrict (markSet (Ioc a 1))) at hMs
  rw [intensity_restrict_markSet] at hMs
  have hbig := lintegral_sol_restrict_add_rpow_le heat W 0 (fun _ => 1) hA
    (measurableSet_Ioc (a := (1:ℝ)) (b := b)) (fun p hp hp' => not_lt.mpr hp.2 hp'.1)
    (meckeOn_of_satisfiesMecke hM _) isTransitionDensity_heat hW
    (isHarmonic_one 0) cs hcl hlMass
    (θ := α-1) (by linarith) (by linarith) q hq
  let v := fun k (ω : Ω) => BK heat W 0 (fun _ => 1) volume cs
    (α-1) κ ((N ω).restrict A) k q
  have hv (k : ℕ) : Measurable (v k) := by
    have h := (measurable_BK_kernel heat W 0 (fun _ => (1:ℝ≥0∞)) (lam := volume)
      measurable_heat hW measurable_const cs (α-1) κ
      (N.restrict hA) k).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
    simpa only [Function.comp_def, Kernel.restrict_apply] using h
  have hK := div_nonneg hα0.le (sub_nonneg.mpr hp.le)
  let Λ := rate218 d (p-1) (α-1) (α/(p-α)) 1
  have hΛ : 0 ≤ Λ := by
    have hdα : (d : ℝ) * (α-1)/2 < 1 := lt_of_le_of_lt (by gcongr) hpd
    exact add_nonneg (add_nonneg (momentRate_pos hK hpd).le (momentRate_pos (by positivity) hpd).le)
      (momentRate_pos (by norm_num) hdα).le
  calc
    _ ≤ ∫⁻ ω, ⨆ k, v k ω ∂P := by
      change (∫⁻ ω, sol heat W 0 (fun _ => 1) (cs + cl)
        ((N ω).restrict A + (N ω).restrict B) q ^ (1+(α-1)) ∂P) ≤ ∫⁻ ω, ⨆ k, v k ω ∂P at hbig
      rw [show 1+(α-1) = α by ring] at hbig
      exact hbig
    _ = ⨆ k, ∫⁻ ω, v k ω ∂P := lintegral_iSup hv (monotone_nat_of_le_succ fun k ω =>
      BK_le_succ heat W 0 (fun _ => 1) cs (α-1) κ _ k q)
    _ ≤ ENNReal.ofReal (4 * Real.exp (Λ * q.1)) := by
      refine iSup_le fun k => ?_
      have h := lintegral_BK_heat_le hMs hW hcs hsMass
        (θ₁ := p-1) (θ₂ := α-1) (by linarith) (by linarith) (by linarith) hpd hK hs
        zero_le_one hκ k q hq
      simpa only [Kernel.restrict_apply] using h
    _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; gcongr


private lemma critical_scale_parameters {β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hb : 1 ≤ b) (hm : α * β^α * Real.log b ≤ 1) :
    let m := α * β^α * Real.log b
    let e := max β (m^(1/α))
    0 < e ∧ e ≤ 1 ∧ β/e ≤ 1 ∧ α*(β/e)^α * Real.log b ≤ 1 ∧ e ≤ β + m^(1/α) := by
  let m := α*β^α*Real.log b
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hβ.le _)) (Real.log_nonneg hb)
  let e := max β (m^(1/α))
  have he : 0 < e := hβ.trans_le (le_max_left _ _)
  have hpow : m ≤ e^α := by
    calc
      m = (m^(1/α))^α := by rw [← Real.rpow_mul hm0,div_mul_cancel₀ _ hα.ne',Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) (le_max_right _ _) hα.le
  refine ⟨he,max_le hβ1 (Real.rpow_le_one hm0 hm (by positivity)),(div_le_one he).mpr (le_max_left _ _),?_,?_⟩
  · rw [Real.div_rpow hβ.le he.le]
    calc
      _ = m / e^α := by dsimp only [m]; ring
      _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos he _)).mpr hpow
  · exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hm0 _)) (le_add_of_nonneg_left hβ.le)

/-- A field with enlarged large marks dominates the whole positive large-mark
tail. Its critical moment is bounded independently of a,b,β. -/
theorem exists_critical_comparison_field (hN : SatisfiesMecke N P (intensity d α))
    {β : ℝ} (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (hlog : α*β^α*Real.log b ≤ 1) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    let R := β + (α*β^α*Real.log b)^(1/α)
    let E := Real.exp (α/(α-1)*T)
    let D := ENNReal.ofReal (Real.exp (-(mass α β 1 b*q.1)))
    ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∫⁻ ω, Y ω^α ∂P) ≤ ENNReal.ofReal (4*Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1*T)) ∧
      ∀ ω, D*cutoffSol α β a 1 (N ω) q ≤ cutoffSol α β a b (N ω) q ∧
        cutoffSol α β a b (N ω) q ≤ D*cutoffSol α β a 1 (N ω) q + ENNReal.ofReal (R*E)*Y ω := by
  let e := max β ((α*β^α*Real.log b)^(1/α))
  have hα0 := zero_lt_one.trans hα
  obtain ⟨he,he1,hδ,hlog',hle⟩ := critical_scale_parameters hα0 hβ hβ1 hb hlog
  let δ := β/e
  have hdpos : 0 < δ := div_pos hβ he
  let W := fun z : ℝ => if z ≤ 1 then weightAll β z else weightAll δ z
  have hW : Measurable W := Measurable.ite measurableSet_Iic (measurable_weightAll _) (measurable_weightAll _)
  have hs (z : ℝ) (hz : z ∈ Ioc a 1) : W z = weightAll β z := if_pos hz.2
  have hl (z : ℝ) (hz : z ∈ Ioc 1 b) : W z = weightAll δ z := if_neg (not_le.mpr hz.1)
  have hsM : ∫⁻ z in Ioc a 1, W z ∂levyMeasure α = ENNReal.ofReal (mass α β a 1) :=
    (setLIntegral_congr_fun measurableSet_Ioc hs).trans
      ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ.le ha ha1))
  have hlM : ∫⁻ z in Ioc 1 b, W z ∂levyMeasure α = ENNReal.ofReal (mass α δ 1 b) :=
    (setLIntegral_congr_fun measurableSet_Ioc hl).trans
      ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hdpos.le zero_lt_one hb))
  have hsp : ∫⁻ z in Ioc a 1, W z^p ∂levyMeasure α ≤ ENNReal.ofReal (α/(p-α)) := by
    calc
      _ ≤ ∫⁻ z in Ioc a 1, weight β 0 1 z^p ∂levyMeasure α := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro z hz
        rw [hs z hz]
        simp [weight,weightAll,show z ∈ Ioc 0 1 from ⟨ha.trans hz.1,hz.2⟩]
      _ ≤ ∫⁻ z, weight β 0 1 z^p ∂levyMeasure α := setLIntegral_le_lintegral _ _
      _ ≤ _ := (lintegral_weight_rpow_le hα0.le hβ.le le_rfl hp).trans (by
        apply ENNReal.ofReal_le_ofReal
        simp only [Real.one_rpow,mul_one]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hα0.le
          (Real.rpow_le_one hβ.le hβ1 (hα0.trans hp).le)) (sub_nonneg.mpr hp.le))
  have hlp : ∫⁻ z in Ioc 1 b, W z^α ∂levyMeasure α ≤ ENNReal.ofReal 1 := by
    have hh := critical_mark_band hα0 hdpos.le zero_lt_one hb
    rw [div_one] at hh
    apply le_trans _ (hh.le.trans (ENNReal.ofReal_le_ofReal hlog'))
    calc
      _ ≤ ∫⁻ z in Ioc 1 b, weight δ 1 b z^α ∂levyMeasure α := by
        exact setLIntegral_mono' measurableSet_Ioc fun z hz => le_of_eq (by rw [hl z hz]; simp [weight,weightAll,hz])
      _ ≤ _ := setLIntegral_le_lintegral _ _
  let A := markSet (X := Fin d → ℝ) (Ioc a 1)
  let B := markSet (X := Fin d → ℝ) (Ioc 1 b)
  let cs := mass α β a 1
  let cl := mass α β 1 b
  let C := mass α δ 1 b
  let Y := fun ω => sol heat W 0 (fun _ => 1) (cs+C) ((N ω).restrict A+(N ω).restrict B) q
  have hy : Measurable Y := by
    have h := (measurable_sol_kernel heat W 0 (fun _ => 1) measurable_heat hW measurable_const (cs+C)
      (N.restrict (measurableSet_markSet (measurableSet_Ioc (a := a) (b := 1))) +
        N.restrict (measurableSet_markSet (measurableSet_Ioc (a := 1) (b := b))))).comp
          (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
    exact h
  refine ⟨Y,hy,critical_two_band_uniform hN hα hp hp2 hd hW (mass_nonneg hα hβ.le ha ha1)
    (mass_nonneg hα hdpos.le zero_lt_one hb) hsM hlM hsp hlp q hq ht,?_⟩
  intro ω
  have hzS : ∀ᵐ z ∂(N ω).restrict A, weightAll β z.2.2 = W z.2.2 :=
    (ae_restrict_mem (measurableSet_markSet measurableSet_Ioc)).mono fun z hz => (hs _ hz).symm
  have hzL : ∀ᵐ z ∂(N ω).restrict B, weightAll β z.2.2 = ENNReal.ofReal e * W z.2.2 := by
    filter_upwards [ae_restrict_mem (μ := N ω) (measurableSet_markSet (measurableSet_Ioc (a := 1) (b := b)))] with z hz
    rw [hl _ hz]
    unfold weightAll
    rw [← ENNReal.ofReal_mul he.le]
    congr 1
    dsimp only [δ]
    have hε : e ≠ 0 := ne_of_gt he
    field_simp [hε]
    rfl
  have h := sol_scale_large_bounds heat (weightAll β) W 0 (fun _ => 1) ((N ω).restrict A) ((N ω).restrict B)
    (measurable_weightAll _) measurable_heat hW measurable_const hzS hzL
    (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he1) cs cl C
    (mass_nonneg hα hβ.le zero_lt_one hb) q hq
  have hbase : sol heat (weightAll β) 0 (fun _ => 1) cs ((N ω).restrict A) q = cutoffSol α β a 1 (N ω) q := by
    rw [← sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioc]; rfl
  have hfull : sol heat (weightAll β) 0 (fun _ => 1) (cs+cl) ((N ω).restrict A + (N ω).restrict B) q =
      cutoffSol α β a b (N ω) q := by
    have hdAB : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'.1
    rw [← Measure.restrict_union hdAB (measurableSet_markSet measurableSet_Ioc)]
    have hAB : A ∪ B = markSet (Ioc a b) := by
      ext z
      change (z.2.2 ∈ Ioc a 1 ∨ z.2.2 ∈ Ioc 1 b) ↔ z.2.2 ∈ Ioc a b
      simp only [mem_Ioc]; grind
    rw [hAB,← sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioc,
      show cs+cl = mass α β a b by dsimp only [cs,cl,mass]; ring]
    rfl
  dsimp only at h
  rw [hbase,hfull,sub_zero] at h
  refine ⟨h.1,h.2.trans (add_le_add le_rfl (mul_le_mul' ?_ le_rfl))⟩
  have hC : C ≤ α/(α-1) := by
    unfold C mass
    rw [Real.one_rpow]
    have hfac : 0 ≤ α*δ/(α-1) := div_nonneg (mul_nonneg hα0.le hdpos.le) (sub_nonneg.mpr hα.le)
    apply (mul_le_of_le_one_right hfac (sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hb) _))).trans
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hα0.le hδ) (sub_nonneg.mpr hα.le)
  rw [← ENNReal.ofReal_mul he.le]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul hle (Real.exp_le_exp.mpr (mul_le_mul hC ht hq (div_nonneg hα0.le (sub_nonneg.mpr hα.le))))
    (Real.exp_pos _).le (he.le.trans hle)

end StablePAM.SectionFour
