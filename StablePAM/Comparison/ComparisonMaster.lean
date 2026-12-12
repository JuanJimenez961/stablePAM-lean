import StablePAM.Comparison.ComparisonItoSplit

/-! The four signed terms of the terminal cutoff comparison. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t p : ℝ}

/-- The comparison identity (4.9), with the concrete cutoff solution, martingale,
heat-window weights, all three mark ranges, and probability-first signed integrals. -/
theorem compensatedM_comparison_identity (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 < t) (W : WindowItoFamily t)
    {h : ℝ → ℝ → ℝ} (hPDE : ∀ s ∈ Ioo 0 t, ∀ x, W.vs s x = -windowClockDensity d α R t s * h s x)
    (hgen : ∀ s ∈ Ioo 0 t, ∀ x, oneSidedGenerator α (W.v s) x = h s x)
    (hmark : ∀ s ∈ Ioo 0 t, ∀ x c, 0 ≤ c →
      Integrable (fun z => jumpRemainder (W.v s) x (c*z)) (levyMeasure α))
    (hsmall : Integrable (fun v : Ω × (ℝ × (Fin d → ℝ)) =>
      markRow α β a b R t (Ioc 0 a) W.v (N v.1) v.2) (P.prod (slabMeasure d t)))
    (hlarge : Integrable (fun v : Ω × (ℝ × (Fin d → ℝ)) =>
      markRow α β a b R t (Ioi b) W.v (N v.1) v.2) (P.prod (slabMeasure d t)))
    (h0 : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      h v.1.1 (compensatedM α β a b R t v.1.1 (N v.2))) ((slabMeasure d t).prod P))
    (h1 : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      comparisonPsiTest α β a b R t h v.1 (N v.2)) ((slabMeasure d t).prod P))
    (h2 : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      (((cutoffSol α β a b (N v.2) v.1).toReal-1) * h v.1.1 (compensatedM α β a b R t v.1.1 (N v.2))))
      ((slabMeasure d t).prod P)) :
    (∫ ω, W.f (compensatedM α β a b R t t (N ω)) ∂P) - W.v 0 0 =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) W.v - comparisonMarkError N P α β a b R t (Ioi b) W.v := by
  let κ := P.prod (slabMeasure d t)
  let X := fun s ω => compensatedM α β a b R t s (N ω)
  let U := fun q ω => (cutoffSol α β a b (N ω) q).toReal
  let B := fun v : Ω × (ℝ × (Fin d → ℝ)) => comparisonWeight d α R t v.2 * h v.2.1 (X v.2.1 v.1)
  let A₁ := fun v : Ω × (ℝ × (Fin d → ℝ)) => comparisonWeight d α R t v.2 * comparisonPsiTest α β a b R t h v.2 (N v.1)
  let A₂ := fun v : Ω × (ℝ × (Fin d → ℝ)) => comparisonWeight d α R t v.2 * ((U v.2 v.1-1)*h v.2.1 (X v.2.1 v.1))
  let row := fun I (v : Ω × (ℝ × (Fin d → ℝ))) => markRow α β a b R t I W.v (N v.1) v.2
  have iB : Integrable B κ := integrable_swap_iff.mpr h0
  have i₁ : Integrable A₁ κ := integrable_swap_iff.mpr h1
  have i₂ : Integrable A₂ κ := integrable_swap_iff.mpr h2
  have is : Integrable (row (Ioc 0 a)) κ := hsmall
  have ib : Integrable (row (Ioi b)) κ := hlarge
  have hs : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hq : ∀ᵐ q ∂slabMeasure d t, q.1 ∈ Ioo 0 t := Measure.quasiMeasurePreserving_fst.tendsto_ae hs
  have he : row (Ioc a b) =ᵐ[κ] (fun v => A₁ v + α*A₂ v + B v - row (Ioc 0 a) v - row (Ioi b) v) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).tendsto_ae hq] with v hv
    have hz := markRow_three (β := β) (R := R) (t := t) (n := N v.1) (q := v.2) ha.le hab (zero_lt_one.trans hα)
      ((W.lip_v _ hv).continuous.measurable) (hgen _ hv) (hmark _ hv)
    change row (Ioc a b) v + row (Ioc 0 a) v + row (Ioi b) v = _ at hz
    change _ = comparisonWeight d α R t v.2 * (markPsi α (U v.2 v.1) * h v.2.1 (X v.2.1 v.1) +
      α*((U v.2 v.1-1)*h v.2.1 (X v.2.1 v.1)) + h v.2.1 (X v.2.1 v.1)) at hz
    change _ = comparisonWeight d α R t v.2 * (markPsi α (U v.2 v.1)*h v.2.1 (X v.2.1 v.1)) +
      α*A₂ v + B v - _ - _
    dsimp only [A₂,B]
    linarith only [hz]
  have i₁₂ : Integrable (fun v => A₁ v + α*A₂ v) κ := i₁.add (i₂.const_mul α)
  have iall : Integrable (fun v => A₁ v + α*A₂ v + B v) κ := i₁₂.add iB
  have ism : Integrable (fun v => A₁ v + α*A₂ v + B v - row (Ioc 0 a) v) κ := iall.sub is
  have im : Integrable (row (Ioc a b)) κ := (ism.sub ib).congr he.symm
  have mr (I : Set ℝ) (hi : Integrable (row I) κ) :
      (∫ v, row I v ∂κ) = comparisonMarkError N P α β a b R t I W.v :=
    integral_prod _ hi
  have bEq : (∫ v, B v ∂κ) = comparisonIntegral P d α R t (fun q ω => h q.1 (X q.1 ω)) := integral_prod _ iB
  have t1Eq : (∫ v, A₁ v ∂κ) = comparisonT1 N P α β a b R t h := integral_prod _ i₁
  have t2Eq : α*(∫ v, A₂ v ∂κ) = comparisonT2 N P α β a b R t h := congrArg (α * ·) (integral_prod _ i₂)
  have dint := (compensatedM_ito_terminal (R := R) hN hα hβ.le ha hab ht W).1
  have D := comparison_drift_eq hα.le hR W hPDE dint h0
  have e := compensatedM_ito_terminal_marks hN hα hβ ha hab hR ht W
  rw [D] at e
  have hik := integral_congr_ae he
  rw [integral_sub ism ib,integral_sub iall is,integral_add i₁₂ iB,integral_add i₁ (i₂.const_mul α),
    integral_const_mul,mr _ im,mr _ is,mr _ ib,bEq,t1Eq,t2Eq] at hik
  linarith only [hik,e]

/-- The same identity with all three weighted integrability hypotheses discharged by the
cutoff moment estimates. Only the analytic generator and the two cutoff integrals remain. -/
theorem compensatedM_comparison_identity_of_bounds_finite_cutoff (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hR : 0 < R) (ht : 0 < t) (W : WindowItoFamily t)
    {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) {g : ℝ → ℝ}
    (hh : ∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ g s) (hg : IntegrableOn g (Ioo 0 t))
    (hPDE : ∀ s ∈ Ioo 0 t, ∀ x, W.vs s x = -windowClockDensity d α R t s * h s x)
    (hgen : ∀ s ∈ Ioo 0 t, ∀ x, oneSidedGenerator α (W.v s) x = h s x)
    (hmark : ∀ s ∈ Ioo 0 t, ∀ x c, 0 ≤ c →
      Integrable (fun z => jumpRemainder (W.v s) x (c*z)) (levyMeasure α))
    (hsmall : Integrable (fun v : Ω × (ℝ × (Fin d → ℝ)) =>
      markRow α β a b R t (Ioc 0 a) W.v (N v.1) v.2) (P.prod (slabMeasure d t)))
    (hlarge : Integrable (fun v : Ω × (ℝ × (Fin d → ℝ)) =>
      markRow α β a b R t (Ioi b) W.v (N v.1) v.2) (P.prod (slabMeasure d t))) :
    (∫ ω, W.f (compensatedM α β a b R t t (N ω)) ∂P) - W.v 0 0 =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) W.v - comparisonMarkError N P α β a b R t (Ioi b) W.v := by
  apply compensatedM_comparison_identity hN hα hβ ha (ha1.trans hb) hR ht W hPDE hgen hmark hsmall hlarge
  · let H := fun (q : ℝ × (Fin d → ℝ)) (ω : Ω) => h q.1 (compensatedM α β a b R t q.1 (N ω))
    have hM := (measurable_compensatedM_time (N := N) (α := α) (β := β) (a := a) (b := b)
      (R := R) (t := t)).comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd :
        Measurable fun v : (ℝ × (Fin d → ℝ)) × Ω => (v.1.1,v.2))
    have hH : Measurable (uncurry H) := hm.comp ((measurable_fst.comp measurable_fst).prodMk hM)
    apply comparison_integrable (X := H) hd hα.le hR hH _ hg
    intro s hs y
    have hE (ω : Ω) : ‖H (s,y) ω‖ₑ ≤ ENNReal.ofReal (g s) := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hh s hs _)
    simpa using lintegral_mono (μ := P) hE
  · exact comparisonT1_integrable_finite_cutoff hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hR hm hh hg
  · exact comparisonT2_integrable hN hd hα hβ.le ha (ha1.trans hb) hR hm hh hg

/-- Unit-budget specialization. -/
theorem compensatedM_comparison_identity_of_bounds (hN : SatisfiesMecke N P (intensity d α))
    (hd : 1 ≤ d) (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 < t) (W : WindowItoFamily t)
    {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) {g : ℝ → ℝ}
    (hh : ∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ g s) (hg : IntegrableOn g (Ioo 0 t))
    (hPDE : ∀ s ∈ Ioo 0 t, ∀ x, W.vs s x = -windowClockDensity d α R t s * h s x)
    (hgen : ∀ s ∈ Ioo 0 t, ∀ x, oneSidedGenerator α (W.v s) x = h s x)
    (hmark : ∀ s ∈ Ioo 0 t, ∀ x c, 0 ≤ c →
      Integrable (fun z => jumpRemainder (W.v s) x (c*z)) (levyMeasure α))
    (hsmall : Integrable (fun v : Ω × (ℝ × (Fin d → ℝ)) =>
      markRow α β a b R t (Ioc 0 a) W.v (N v.1) v.2) (P.prod (slabMeasure d t)))
    (hlarge : Integrable (fun v : Ω × (ℝ × (Fin d → ℝ)) =>
      markRow α β a b R t (Ioi b) W.v (N v.1) v.2) (P.prod (slabMeasure d t))) :
    (∫ ω, W.f (compensatedM α β a b R t t (N ω)) ∂P) - W.v 0 0 =
      comparisonT1 N P α β a b R t h + comparisonT2 N P α β a b R t h -
      comparisonMarkError N P α β a b R t (Ioc 0 a) W.v - comparisonMarkError N P α β a b R t (Ioi b) W.v :=
  compensatedM_comparison_identity_of_bounds_finite_cutoff hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht W hm hh hg hPDE hgen hmark hsmall hlarge

end StablePAM.SectionFour
