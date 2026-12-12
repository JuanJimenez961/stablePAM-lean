import StablePAM.Comparison.ComparisonT1
import StablePAM.Comparison.AbsoluteComparisonEnvelope
import StablePAM.Comparison.RetainedLower

/-! The large-coupling branch of the T₁ lower estimate (4.27). -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour
attribute [local irreducible] cutoffSol compensatedM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t p : ℝ}

theorem comparisonT1_congr_time {h k : ℝ → ℝ → ℝ} (he : ∀ s ∈ Ioo 0 t, h s = k s) :
    comparisonT1 N P α β a b R t h = comparisonT1 N P α β a b R t k := by
  unfold comparisonT1 comparisonIntegral
  apply integral_congr_ae; apply ae_of_all; intro ω
  apply integral_congr_ae
  have hq : ∀ᵐ q : ℝ × (Fin d → ℝ) ∂(volume.restrict (Ioo 0 t)).prod volume, q.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hq] with q hq
  simp only [comparisonPsiTest,he q.1 hq]

/-- (4.27) for the actual stable absolute-value generator and the actual cutoff martingale. -/
theorem comparisonT1_lower_bounded {d : ℕ} {α p t Λ : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hΛ : 0≤Λ) :
    ∃ R₀ c₃ : ℝ, 1 ≤ R₀ ∧ 0 < c₃ ∧ ∀ {R β a b : ℝ}, R₀ ≤ R → 0 < β → β ≤ 1 →
      0 < a → a ≤ 1 → b = R^((d:ℝ)/α+1/(α-1)) → R^(-(3/(4*α))) ≤ β → α*β^α*Real.log b ≤ Λ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      c₃*(β^α*Real.log R) ≤ comparisonT1 N P α β a b R t (fun s => oneSidedGenerator α
        (smoothedAbs (standardStableLaw α hα (hp.trans hp2)) (windowClockScale d α (stableNormalization α) R t s))) := by
  obtain ⟨R₁,K,c₂,hR₁,hK,hc₂,hret⟩ := retained_compensatedM_large_branch_bounded hd hα hp hp2 hpd ht hΛ
  obtain ⟨k,hk,hpos⟩ := standardStable_generator_uniform_positive hd hα (hp.trans hp2) (zero_lt_one.trans_le hK) ht
  let R₀ := max R₁ (windowClockRadius d α t)
  let c₃ := (t/4)*(2:ℝ)^(d-1)*k*c₂
  refine ⟨R₀,c₃,hR₁.trans (le_max_left _ _),by dsimp [c₃]; positivity,?_⟩
  intro R β a b hR₀ hβ hβ1 ha ha1 hb hbranch hlog Ω _ P _ N _ hN
  have hR1 := (le_max_left _ _).trans hR₀
  have hclock := (le_max_right _ _).trans hR₀
  have hR := hR₁.trans hR1
  have hb1 : 1 ≤ b := by rw [hb]; apply Real.one_le_rpow hR; positivity [sub_pos.mpr hα,zero_lt_one.trans hα]
  let μ : Measure ℝ := standardStableLaw α hα (hp.trans hp2)
  let h := absoluteWindowTest d α μ R t
  have hm := measurable_absoluteWindowTest (d := d) (α := α) (R := R) (t := t) μ
  obtain ⟨L,hL,hupper⟩ := absoluteWindowTest_bound (t := t) hd hα (hp.trans hp2)
  have he : -1 < -(α-1)/α := by rw [lt_div_iff₀ (zero_lt_one.trans hα)]; linarith
  let X := fun (q : ℝ × (Fin d → ℝ)) (ω : Ω) => comparisonPsiTest α β a b R t h q (N ω)
  let W := comparisonWeight d α R t
  let M := (volume.restrict (Ioo 0 t)).prod (volume : Measure (Fin d → ℝ))
  have hI : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => W v.1 * X v.1 v.2) (M.prod P) :=
    comparisonT1_integrable_finite_cutoff hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb1
      (zero_lt_one.trans_le hR) hm (hupper R hclock) ((integrableOn_time_rpow ht he).const_mul L)
  have hX : Measurable (uncurry X) := measurable_comparisonPsiTest hm
  have hW : Measurable W := measurable_comparisonWeight
  have hnn (q : ℝ × (Fin d → ℝ)) (ω : Ω) : 0 ≤ X q ω :=
    mul_nonneg (markPsi_nonneg hα.le ENNReal.toReal_nonneg) (absoluteWindowTest_nonneg hα _ _ _)
  have heq := comparisonT1_congr_time (N := N) (P := P) (α := α) (β := β) (a := a) (b := b) (R := R)
    (h := fun s => oneSidedGenerator α (smoothedAbs μ (windowClockScale d α (stableNormalization α) R t s)))
    (k := h) (fun s hs => funext fun x => standardStable_generator_identity hd hα (hp.trans hp2) hclock hs.1.le hs.2 x)
  rw [heq]
  have hnonneg : 0 ≤ comparisonT1 N P α β a b R t h :=
    integral_nonneg fun ω => integral_nonneg fun q => mul_nonneg (comparisonWeight_nonneg _) (hnn q ω)
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  have hT : ENNReal.ofReal (comparisonT1 N P α β a b R t h) =
      ∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (W (s,y)) * ∫⁻ ω, ENNReal.ofReal (X (s,y) ω) ∂P := by
    change ENNReal.ofReal (∫ ω, ∫ q, W q * X q ω ∂M ∂P) = _
    have hme : Measurable (fun z : (ℝ × (Fin d → ℝ)) × Ω => ENNReal.ofReal (W z.1 * X z.1 z.2)) :=
      ENNReal.measurable_ofReal.comp ((hW.comp measurable_fst).mul hX)
    rw [← integral_integral_swap hI,← integral_prod _ hI,ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun v => mul_nonneg (comparisonWeight_nonneg _) (hnn v.1 v.2)),
      lintegral_prod _ hme.aemeasurable]
    have ew (q) : (∫⁻ ω, ENNReal.ofReal (W q * X q ω) ∂P) =
        ENNReal.ofReal (W q) * ∫⁻ ω, ENNReal.ofReal (X q ω) ∂P := by
      simp_rw [ENNReal.ofReal_mul (show 0 ≤ W q from comparisonWeight_nonneg q)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    dsimp only
    simp_rw [ew]
    exact lintegral_prod _ (((ENNReal.measurable_ofReal.comp hW).mul
      (ENNReal.measurable_ofReal.comp hX).lintegral_prod_right').aemeasurable)
  rw [hT]
  let rateR := β^α*Real.log R
  have hrate : 0 ≤ rateR := mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.log_nonneg hR)
  let Q := Ioo (t/2) (3*t/4)
  have incl : Q ⊆ Ioo 0 t := by intro s hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hq (s : ℝ) (hs : s ∈ Q) (y : Fin d → ℝ) :
      ENNReal.ofReal (k*(c₂*rateR)) ≤ ∫⁻ ω, ENNReal.ofReal (X (s,y) ω) ∂P := by
    have hs' : s ∈ Icc (t/2) (3*t/4) := Ioo_subset_Icc_self hs
    let E := {ω : Ω | |compensatedM α β a b R t s (N ω)| ≤ K}
    have hE : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp measurable_compensatedM) measurable_const
    let Y := fun ω => markPsi α (cutoffSol α β a b (N ω) (s,y)).toReal
    have hY (ω : Ω) : 0 ≤ Y ω := markPsi_nonneg hα.le ENNReal.toReal_nonneg
    have hi := integrable_markPsi_cutoff (s,y) hN hα hβ.le ha (ha1.trans hb1) hp hp2 hpd (incl hs).1.le
    have h₁ : c₂*rateR ≤ ∫ ω in E, Y ω ∂P := hret hR1 hβ hβ1 ha ha1 hb hbranch hlog (s,y) hs' hN
    have h₂ (ω : Ω) (hω : ω ∈ E) : k ≤ h s (compensatedM α β a b R t s (N ω)) := by
      have e := standardStable_generator_identity hd hα (hp.trans hp2) hclock (incl hs).1.le (incl hs).2
        (compensatedM α β a b R t s (N ω))
      exact (hpos R hclock s hs' _ hω).trans_eq e
    calc
      _ ≤ ENNReal.ofReal (k*∫ ω in E, Y ω ∂P) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ hk.le)
      _ = ∫⁻ ω in E, ENNReal.ofReal (k*Y ω) ∂P := by
        rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.integrableOn.const_mul _)
          (ae_of_all _ fun ω => mul_nonneg hk.le (hY ω))]
      _ ≤ ∫⁻ ω in E, ENNReal.ofReal (X (s,y) ω) ∂P := by
        apply setLIntegral_mono' hE; intro ω hω
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (h₂ ω hω) (hY ω)).trans_eq (mul_comm _ _))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hspace (s : ℝ) (hs : s ∈ Q) :
      ENNReal.ofReal ((2:ℝ)^(d-1)*(k*(c₂*rateR))) ≤
      ∫⁻ y, ENNReal.ofReal (W (s,y))*∫⁻ ω, ENNReal.ofReal (X (s,y) ω) ∂P := by
    calc
      _ ≤ ENNReal.ofReal (windowClockDensity d α R t s) * ENNReal.ofReal (k*(c₂*rateR)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(d-1))]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (windowClockDensity_large hd hα.le hclock (incl hs)).1) le_rfl
      _ = ∫⁻ y, ENNReal.ofReal (W (s,y))*ENNReal.ofReal (k*(c₂*rateR)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_comparisonWeight hα.le (zero_lt_one.trans_le hR) (incl hs)]
      _ ≤ _ := lintegral_mono fun y => mul_le_mul' le_rfl (hq s hs y)
  calc
    _ = ∫⁻ _s in Q, ENNReal.ofReal ((2:ℝ)^(d-1)*(k*(c₂*rateR))) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,show 3*t/4-t/2=t/4 by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [c₃,rateR]; ring
    _ ≤ ∫⁻ s in Q, ∫⁻ y, ENNReal.ofReal (W (s,y))*∫⁻ ω, ENNReal.ofReal (X (s,y) ω) ∂P :=
      setLIntegral_mono' measurableSet_Ioo hspace
    _ ≤ _ := lintegral_mono_set incl

/-- Unit-budget specialization of (4.27). -/
theorem comparisonT1_lower {d : ℕ} {α p t : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) :
    ∃ R₀ c₃ : ℝ, 1 ≤ R₀ ∧ 0 < c₃ ∧ ∀ {R β a b : ℝ}, R₀ ≤ R → 0 < β → β ≤ 1 →
      0 < a → a ≤ 1 → b = R^((d:ℝ)/α+1/(α-1)) → R^(-(3/(4*α))) ≤ β → α*β^α*Real.log b ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      c₃*(β^α*Real.log R) ≤ comparisonT1 N P α β a b R t (fun s => oneSidedGenerator α
        (smoothedAbs (standardStableLaw α hα (hp.trans hp2)) (windowClockScale d α (stableNormalization α) R t s))) :=
  comparisonT1_lower_bounded hd hα hp hp2 hpd ht zero_le_one

end StablePAM.SectionFour
