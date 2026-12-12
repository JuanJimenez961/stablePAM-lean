import StablePAM.Comparison.ComparisonIntegral
import StablePAM.Comparison.ComparisonPsi
import StablePAM.Comparison.ComparisonTime

/-! The upper rate of the nonlinear term in the comparison formula (4.10). -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour
attribute [local irreducible] cutoffSol compensatedM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t p : ℝ}

noncomputable def comparisonPsiTest (α β a b R t : ℝ) (h : ℝ → ℝ → ℝ)
    (q : ℝ × (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  markPsi α (cutoffSol α β a b n q).toReal * h q.1 (compensatedM α β a b R t q.1 n)

noncomputable def comparisonT1 (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β a b R t : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  comparisonIntegral P d α R t fun q ω => comparisonPsiTest α β a b R t h q (N ω)

theorem measurable_comparisonPsiTest {h : ℝ → ℝ → ℝ} (hh : Measurable (uncurry h)) :
    Measurable fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonPsiTest α β a b R t h v.1 (N v.2) := by
  have hM := (measurable_compensatedM_time (α := α) (β := β) (a := a) (b := b) (R := R) (t := t) (N := N)).comp
    (by fun_prop : Measurable fun v : (ℝ × (Fin d → ℝ)) × Ω => (v.1.1,v.2))
  have hψ : Measurable (markPsi α) := by unfold markPsi; fun_prop
  exact (hψ.comp measurable_cutoffSol.ennreal_toReal).mul (hh.comp ((measurable_fst.comp measurable_fst).prodMk hM))

private theorem lintegral_comparisonPsiTest_of_moment
    {D : ℝ} (hD : 0 ≤ D) (q : ℝ × (Fin d → ℝ))
    (hψ : (∫⁻ ω, ‖markPsi α (cutoffSol α β a b (N ω) q).toReal‖ₑ ∂P) ≤ ENNReal.ofReal D)
    {h : ℝ → ℝ → ℝ} {g : ℝ} (hh : ∀ x, |h q.1 x| ≤ g) :
    (∫⁻ ω, ‖comparisonPsiTest α β a b R t h q (N ω)‖ₑ ∂P) ≤ ENNReal.ofReal (D*g) := by
  calc
    _ ≤ ∫⁻ ω, ‖markPsi α (cutoffSol α β a b (N ω) q).toReal‖ₑ * ENNReal.ofReal g ∂P := by
      apply lintegral_mono; intro ω
      dsimp only
      unfold comparisonPsiTest
      rw [eNorm_mul]
      apply mul_le_mul' le_rfl
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hh _)
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hD]
      exact mul_le_mul' hψ le_rfl

theorem lintegral_comparisonPsiTest_le (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1)
    (q : ℝ × (Fin d → ℝ)) (hs : q.1 ∈ Ioo 0 t) {h : ℝ → ℝ → ℝ} {g : ℝ}
    (hh : ∀ x, |h q.1 x| ≤ g) :
    (∫⁻ ω, ‖comparisonPsiTest α β a b R t h q (N ω)‖ₑ ∂P) ≤
      ENNReal.ofReal (criticalPsiCost d α p t * β^α*(1+Real.log b)*g) := by
  have hC : 0 ≤ criticalPsiCost d α p t * β^α*(1+Real.log b) := by
    positivity [criticalPsiCost_nonneg d (zero_lt_one.trans hα).le (p := p) (t := t),Real.log_nonneg hb]
  exact lintegral_comparisonPsiTest_of_moment hC q
    (lintegral_markPsi_rate hN hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog q hs.1.le hs.2.le) hh

theorem comparisonT1_integrable_finite_cutoff (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hR : 0 < R) {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) {g : ℝ → ℝ}
    (hh : ∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ g s) (hg : IntegrableOn g (Ioo 0 t)) :
    Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      comparisonPsiTest α β a b R t h v.1 (N v.2)) (((volume.restrict (Ioo 0 t)).prod volume).prod P) := by
  by_cases ht : 0 ≤ t
  · let m := α*β^α*Real.log b
    have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (zero_lt_one.trans hα).le (Real.rpow_nonneg hβ.le _)) (Real.log_nonneg hb)
    obtain ⟨D,hD,H⟩ := lintegral_markPsi_rate_bounded hα hp hp2 hpd ht hm0
    apply comparison_integrable (X := fun q ω => comparisonPsiTest α β a b R t h q (N ω))
      (g := fun s => (D*β^α*(1+Real.log b))*g s) hd hα.le hR (measurable_comparisonPsiTest hm) _ (hg.const_mul _)
    intro s hs y
    exact lintegral_comparisonPsiTest_of_moment (by positivity [Real.log_nonneg hb]) (s,y)
      (H hN hβ hβ1 ha ha1 hb le_rfl (s,y) hs.1.le hs.2.le) (hh s hs)
  · simp [Ioo_eq_empty_of_le (le_of_not_ge ht)]

theorem comparisonT1_integrable (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1)
    (hR : 0 < R) {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) {g : ℝ → ℝ}
    (hh : ∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ g s) (hg : IntegrableOn g (Ioo 0 t)) :
    Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      comparisonPsiTest α β a b R t h v.1 (N v.2)) (((volume.restrict (Ioo 0 t)).prod volume).prod P) := comparisonT1_integrable_finite_cutoff hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hR hm hh hg

/-- (4.10) for a time-dependent test satisfying the generator sup norm bound. -/
theorem comparisonT1_rate_bounded {d : ℕ} {α p t K L : ℝ} (hd : 1 ≤ d) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a b R : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b →
      α*β^α*Real.log b ≤ L → 0 < R → ∀ (h : ℝ → ℝ → ℝ), Measurable (uncurry h) →
      (∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ K*(t-s)^(-(α-1)/α)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      |comparisonT1 N P α β a b R t h| ≤ C*β^α*(1+Real.log b) := by
  have hα0 := zero_lt_one.trans hα
  let e := -(α-1)/α
  have he : -1 < e := by dsimp [e]; rw [lt_div_iff₀ hα0]; linarith
  obtain ⟨D,hD,Hψ⟩ := lintegral_markPsi_rate_bounded hα hp hp2 hpd ht.le hL
  let I := t^(e+1)/(e+1)
  have hI : 0 ≤ I := by dsimp [I]; positivity [show 0 < e+1 by linarith]
  refine ⟨(2:ℝ)^d * D * K * I,by positivity,?_⟩
  intro β a b R hβ hβ1 ha ha1 hb hlog hR h hm hh Ω _ P _ N _ hN
  let X := fun (q : ℝ × (Fin d → ℝ)) (ω : Ω) => comparisonPsiTest α β a b R t h q (N ω)
  let A := D*β^α*(1+Real.log b)*K
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.log_nonneg hb]
  have hi := comparisonT1_integrable_finite_cutoff hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hR hm hh
    ((integrableOn_time_rpow ht he).const_mul K)
  have hpt (s : ℝ) (hs : s ∈ Ioo 0 t) (y : Fin d → ℝ) : ‖∫ ω, X (s,y) ω ∂P‖ₑ ≤ ENNReal.ofReal (A*(t-s)^e) := by
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    exact (lintegral_comparisonPsiTest_of_moment (R := R) (t := t) (by positivity [Real.log_nonneg hb]) (s,y)
      (Hψ hN hβ hβ1 ha ha1 hb hlog (s,y) hs.1.le hs.2.le) (hh s hs)).trans_eq
      (by dsimp only [A,e]; congr 1; ring)
  have H := comparisonIntegral_enorm_le hd hα.le hR (measurable_comparisonPsiTest hm) hi hpt
  have hI' := (integrableOn_time_rpow ht he).const_mul A
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun s => A*(t-s)^e := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI' hn,integral_const_mul,integral_time_rpow ht he,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^d),Real.eNorm_eq_ofReal_abs] at H
  have H' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (2:ℝ)^d*(A*I))).mp H
  exact H'.trans_eq (by dsimp [A]; ring)

/-- (4.10) for a time-dependent test satisfying the generator sup norm bound. -/
theorem comparisonT1_rate {d : ℕ} {α p t K : ℝ} (hd : 1 ≤ d) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a b R : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b →
      α*β^α*Real.log b ≤ 1 → 0 < R → ∀ (h : ℝ → ℝ → ℝ), Measurable (uncurry h) →
      (∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ K*(t-s)^(-(α-1)/α)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      |comparisonT1 N P α β a b R t h| ≤ C*β^α*(1+Real.log b) :=
  comparisonT1_rate_bounded hd hα hp hp2 hpd ht hK zero_le_one

end StablePAM.SectionFour
