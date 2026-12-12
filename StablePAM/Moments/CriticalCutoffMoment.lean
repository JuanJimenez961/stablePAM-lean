import StablePAM.Moments.GeneralMoment
import StablePAM.Comparison.RetainedMarks

/-! Uniform critical moment of the finite-band field in the Section 4 regime. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b p : ℝ}

/-- Uncentered critical moment for any finite cap on the large-mark moment.
The cap enters only in the large-mark rate of the two-layer estimate. -/
theorem critical_field_uniform_bounded (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hpd : (d : ℝ) * (p-1)/2 < 1)
    {L : ℝ} (hL : 0 ≤ L) (hlog : α * β ^ α * Real.log b ≤ L) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) {T : ℝ} (ht : q.1 ≤ T) :
    ∫⁻ ω, cutoffSol α β a b (N ω) q ^ α ∂P ≤ ENNReal.ofReal
      (4 * Real.exp (rate218 d (p-1) (α-1) (α / (p-α)) L * T)) := by
  let ν := levyMeasure α
  let A := markSet (X := Fin d → ℝ) (Ioc a 1)
  let B := markSet (X := Fin d → ℝ) (Ioc 1 b)
  let κ := ∫⁻ z in Ioc 1 b, weightAll β z ^ (1 + (α-1)) ∂ν
  have hα0 := zero_lt_one.trans hα
  have hp0 := hα0.trans hp
  have hκ : κ ≤ ENNReal.ofReal L := by
    have h := critical_mark_band hα0 hβ zero_lt_one hb
    rw [div_one] at h
    calc
      κ = ∫⁻ z, weight β 1 b z ^ α ∂ν := by
        simp_rw [weight_rpow hβ zero_le_one hα0]
        rw [lintegral_indicator measurableSet_Ioc]
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro z hz
        dsimp [weightAll]
        rw [show 1 + (α-1) = α by ring, ← Real.mul_rpow hβ (zero_lt_one.trans hz.1).le,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hβ (zero_lt_one.trans hz.1).le) hα0.le]
      _ ≤ _ := h.le.trans (ENNReal.ofReal_le_ofReal hlog)
  have hs : (∫⁻ z in Ioc a 1, weightAll β z ^ (1+(p-1)) ∂ν) ≤ ENNReal.ofReal (α/(p-α)) := by
    rw [show 1+(p-1) = p by ring]
    calc
      _ ≤ ∫⁻ z in Ioc a 1, weight β 0 1 z ^ p ∂ν := setLIntegral_mono' measurableSet_Ioc fun z hz =>
        le_of_eq (by simp [weight, weightAll, indicator_of_mem (show z ∈ Ioc 0 1 from ⟨ha.trans hz.1,hz.2⟩)])
      _ ≤ ∫⁻ z, weight β 0 1 z ^ p ∂ν := setLIntegral_le_lintegral _ _
      _ ≤ _ := (lintegral_weight_rpow_le hα0.le hβ le_rfl hp).trans (by
        apply ENNReal.ofReal_le_ofReal
        simp only [Real.one_rpow, mul_one]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hα0.le
          (Real.rpow_le_one hβ hβ1 hp0.le)) (sub_nonneg.mpr hp.le))
  have hA : MeasurableSet A := measurableSet_markSet measurableSet_Ioc
  have hMs := satisfiesMecke_restrict hM hA
  change SatisfiesMecke _ _ ((intensity d α).restrict (markSet (Ioc a 1))) at hMs
  rw [intensity_restrict_markSet] at hMs
  have hsMass : (∫⁻ z in Ioc a 1, weightAll β z ∂ν) = ENNReal.ofReal (mass α β a 1) :=
    (lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ ha ha1)
  have hlMass : (∫⁻ z in Ioc 1 b, weightAll β z ∂ν) = ENNReal.ofReal (mass α β 1 b) :=
    (lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ zero_lt_one hb)
  have hbig := lintegral_sol_restrict_add_rpow_le heat (weightAll β) 0 (fun _ => 1) hA
    (measurableSet_Ioc (a := (1:ℝ)) (b := b)) (fun p hp hp' => not_lt.mpr hp.2 hp'.1)
    (meckeOn_of_satisfiesMecke hM _) isTransitionDensity_heat (measurable_weightAll β)
    (isHarmonic_one 0) (mass α β a 1) (mass_nonneg hα hβ zero_lt_one hb) hlMass
    (θ := α-1) (by linarith) (by linarith) q hq
  have hu (ω : Ω) : (N ω).restrict A + (N ω).restrict B = (N ω).restrict (markSet (Ioc a b)) := by
    have hd : Disjoint A B := Set.disjoint_left.mpr (fun _ h h' => not_lt.mpr h.2 h'.1)
    rw [← Measure.restrict_union hd
      (measurableSet_markSet measurableSet_Ioc)]
    congr 1
    ext x
    change (x.2.2 ∈ Ioc a 1 ∨ x.2.2 ∈ Ioc 1 b) ↔ x.2.2 ∈ Ioc a b
    simp only [mem_Ioc]
    grind
  have hm : mass α β a 1 + mass α β 1 b = mass α β a b := by unfold mass; ring
  have hcut (ω : Ω) : cutoffSol α β a b (N ω) q =
      sol heat (weightAll β) 0 (fun _ => 1) (mass α β a b) ((N ω).restrict (markSet (Ioc a b))) q := by
    rw [← sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioc]
    rfl
  let v := fun k (ω : Ω) => BK heat (weightAll β) 0 (fun _ => 1) volume (mass α β a 1)
    (α-1) κ ((N ω).restrict A) k q
  have hv (k : ℕ) : Measurable (v k) := by
    have h := (measurable_BK_kernel heat (weightAll β) 0 (fun _ => (1:ℝ≥0∞)) (lam := volume)
      measurable_heat (measurable_weightAll β) measurable_const (mass α β a 1) (α-1) κ
      (N.restrict hA) k).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
    simpa only [Function.comp_def, Kernel.restrict_apply] using h
  have hK := div_nonneg hα0.le (sub_nonneg.mpr hp.le)
  let Λ := rate218 d (p-1) (α-1) (α/(p-α)) L
  have hΛ : 0 ≤ Λ := by
    have hdα : (d : ℝ) * (α-1)/2 < 1 := lt_of_le_of_lt (by gcongr) hpd
    exact add_nonneg (add_nonneg (momentRate_pos hK hpd).le (momentRate_pos (by positivity) hpd).le)
      (momentRate_pos (by positivity) hdα).le
  calc
    _ ≤ ∫⁻ ω, ⨆ k, v k ω ∂P := by
      change (∫⁻ ω, sol heat (weightAll β) 0 (fun _ => 1) (mass α β a 1 + mass α β 1 b)
        ((N ω).restrict A + (N ω).restrict B) q ^ (1+(α-1)) ∂P) ≤ ∫⁻ ω, ⨆ k, v k ω ∂P at hbig
      simp_rw [hu, hm, ← hcut, show 1+(α-1) = α by ring] at hbig
      exact hbig
    _ = ⨆ k, ∫⁻ ω, v k ω ∂P := lintegral_iSup hv (monotone_nat_of_le_succ fun k ω =>
      BK_le_succ heat (weightAll β) 0 (fun _ => 1) (mass α β a 1) (α-1) κ _ k q)
    _ ≤ ENNReal.ofReal (4 * Real.exp (Λ * q.1)) := by
      refine iSup_le fun k => ?_
      have h := lintegral_BK_heat_le hMs (measurable_weightAll β) (mass_nonneg hα hβ ha ha1) hsMass
        (θ₁ := p-1) (θ₂ := α-1) (by linarith) (by linarith) (by linarith) hpd hK hs
        hL hκ k q hq
      simpa only [Kernel.restrict_apply] using h
    _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; gcongr

/-- The unit-budget specialization used in Section 4. -/
theorem critical_field_uniform (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hpd : (d : ℝ) * (p-1)/2 < 1)
    (hlog : α * β ^ α * Real.log b ≤ 1) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) {T : ℝ} (ht : q.1 ≤ T) :
    ∫⁻ ω, cutoffSol α β a b (N ω) q ^ α ∂P ≤ ENNReal.ofReal
      (4 * Real.exp (rate218 d (p-1) (α-1) (α / (p-α)) 1 * T)) :=
  critical_field_uniform_bounded hM hα hβ hβ1 ha ha1 hb hp hp2 hpd zero_le_one hlog q hq ht

end StablePAM.SectionFour
