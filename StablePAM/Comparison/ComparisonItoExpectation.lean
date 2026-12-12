import StablePAM.Comparison.ComparisonItoProcess
import StablePAM.Solution.Compensated

/-! Compensation for measurable transforms of the actual window jump and its strict past. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
namespace StablePAM.SectionFour

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

noncomputable def windowTransform (F : ℝ → ℝ → ℝ → ℝ) (α β a b R t : ℝ)
    (p : WindowAtom d) (n : Measure (WindowAtom d)) :=
  F p.1 (preWindowM α β a b R t p.1 n) (windowJump α β a b R t n p)

theorem measurable_windowTransform {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Measurable fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) :
    Measurable fun v : Ω × WindowAtom d => windowTransform F α β a b R t v.2 (N v.1) :=
  hF.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_preWindowM.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      measurable_windowJump))

theorem windowTransform_add_dirac (F : ℝ → ℝ → ℝ → ℝ) (n : Measure (WindowAtom d)) (p z : WindowAtom d)
    (hz : z.1 ≤ p.1) :
    windowTransform F α β a b R t z (n + Measure.dirac p) = windowTransform F α β a b R t z n := by
  simp only [windowTransform,preWindowM_add_dirac n p hz,windowJump_add_dirac n p z hz]

/-- For any measurable transform with linear growth in the jump size, both random
integrals are integrable, the compensated integral has mean zero, and the expected
configuration integral is the expected intensity integral. -/
theorem windowTransform_compensation (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ → ℝ} (hF : Measurable fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ s x j, ‖F s x j‖ ≤ C * ‖j‖) :
    let G := windowTransform (d := d) F α β a b R t
    (Integrable (fun ω => ∫ z, G z (N ω) ∂N ω) P) ∧
    (Integrable (fun ω => ∫ z, G z (N ω) ∂intensity d α) P) ∧
    (∫ ω, ∫ z, G z (N ω) ∂N ω ∂P) = (∫ ω, ∫ z, G z (N ω) ∂intensity d α ∂P) ∧
    (∫ ω, compInt G (intensity d α) (N ω) ∂P) = 0 := by
  let G := windowTransform (d := d) F α β a b R t
  let W := stoppedWeight (d := d) α β a b R t t
  let k := R ^ (-(d:ℝ)/α) / β
  let K := ENNReal.ofReal C * ‖k‖ₑ
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hm : Measurable fun v : Ω × WindowAtom d => G v.2 (N v.1) := measurable_windowTransform hF
  have he (z : WindowAtom d) (n : Measure (WindowAtom d)) : ‖G z n‖ₑ ≤ K * W n z := by
    have hb := ENNReal.ofReal_le_ofReal (hbound z.1 (preWindowM α β a b R t z.1 n) (windowJump α β a b R t n z))
    rw [ENNReal.ofReal_mul hC,ofReal_norm,ofReal_norm] at hb
    refine hb.trans ?_
    change ENNReal.ofReal C * ‖k * (W n z).toReal‖ₑ ≤ _
    rw [eNorm_mul,← mul_assoc]
    refine mul_le_mul_right ?_ K
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hmean := stoppedWeight_combined_mean (R := R) (t := t) (s := t) hN hα hβ ha hab le_rfl
  have hfin : (∫⁻ ω, ∫⁻ z, W (N ω) z ∂(N ω + intensity d α) ∂P) ≠ ∞ := by
    rw [show (∫⁻ ω, ∫⁻ z, W (N ω) z ∂(N ω + intensity d α) ∂P) = _ from hmean]
    finiteness
  have htot : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂(N ω + intensity d α) ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hfin)
    calc
      _ ≤ ∫⁻ ω, ∫⁻ z, K * W (N ω) z ∂(N ω + intensity d α) ∂P :=
        lintegral_mono fun ω => lintegral_mono fun z => he z (N ω)
      _ = _ := by simp_rw [lintegral_const_mul' _ _ hK]
  have hNfin : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂N ω ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top htot (lintegral_mono fun ω => lintegral_mono' (Measure.le_add_right le_rfl) le_rfl)
  have hmu : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top htot (lintegral_mono fun ω => lintegral_mono' (Measure.le_add_left le_rfl) le_rfl)
  have hpred (z : WindowAtom d) (n : Measure (WindowAtom d)) : G z (n + Measure.dirac z) = G z n :=
    windowTransform_add_dirac F n z z le_rfl
  have hm' : Measurable fun v : WindowAtom d × Ω => G v.1 (N v.2) := hm.comp measurable_swap
  have hm'' : Measurable fun v : WindowAtom d × Ω => G v.1 (N v.2 + Measure.dirac v.1) := by
    simpa only [hpred] using hm'
  have eq₁ := integral_integral_mecke (meckeOn_of_satisfiesMecke hN univ) hm' hm''
    (fun _ _ h => (h trivial).elim) hNfin
  simp only [hpred] at eq₁
  have hp : Integrable (fun v : Ω × WindowAtom d => G v.2 (N v.1)) (P.prod (intensity d α)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral,lintegral_prod _ hm.eNorm.aemeasurable] using hmu.lt_top
  have eq₂ := integral_integral_swap (f := fun ω z => G z (N ω)) hp
  have eq₃ := eq₁.trans eq₂.symm
  have h₁ := integrable_integral_kernel (f := fun ω z => G z (N ω)) (Q := P) (κ := N) hm hNfin
  have h₂ := integrable_integral_kernel (f := fun ω z => G z (N ω)) (Q := P) (κ := Kernel.const Ω (intensity d α)) hm
    (by simpa only [Kernel.const_apply] using hmu)
  simp only [Kernel.const_apply] at h₂
  refine ⟨h₁,h₂,eq₃,?_⟩
  simp only [compInt]
  change (∫ ω, (∫ p, G p (N ω) ∂N ω) - (∫ p, G p (N ω) ∂intensity d α) ∂P) = 0
  rw [integral_sub h₁ h₂,eq₃,sub_self]

end StablePAM.SectionFour
