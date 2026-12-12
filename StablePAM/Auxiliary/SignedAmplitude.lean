import StablePAM.Auxiliary.SignedAmplitudeMarks

/-! Appendix A.1. A first absolute moment bound for signed predictable stable amplitudes. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM.SectionFour

noncomputable def signedAmplitudeField {d : ℕ} (I : Set ℝ)
    (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ) (z : Atom (Fin d → ℝ))
    (n : Measure (Atom (Fin d → ℝ))) : ℝ := signedMark I (F (z.1,z.2.1) n) z.2.2

noncomputable def signedAmplitudeMoment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (N : Kernel Ω (Atom (Fin d → ℝ))) (α : ℝ) (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|F (s,y) (N ω)|^α)) ∂P

lemma measurable_signedAmplitudeField {d : ℕ} {I : Set ℝ} (hI : MeasurableSet I)
    {F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ} (hF : Measurable (uncurry F)) :
    Measurable (uncurry (signedAmplitudeField I F)) := by
  let G := signedAmplitudeField I F
  classical
  let D := fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) => F (u.1.1,u.1.2.1) u.2 * u.1.2.2
  have e : uncurry G = {u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) | u.1.2.2 ∈ I}.indicator D := by
    funext u; by_cases h : u.1.2.2 ∈ I <;> simp [uncurry,G,D,signedAmplitudeField,signedMark,h]
  rw [e]
  have hD : Measurable D := (hF.comp (by fun_prop : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
    ((u.1.1,u.1.2.1),u.2))).mul (by fun_prop)
  exact hD.indicator (hI.preimage (by fun_prop))

lemma predictable_signedAmplitudeField {d : ℕ} (I : Set ℝ)
    {F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ}
    (hPred : ∀ q x n, q.1 ≤ x.1 → F q (n+Measure.dirac x) = F q n) : IsPredictableFun (signedAmplitudeField I F) := by
  intro z x n hz
  unfold signedAmplitudeField
  rw [hPred _ _ _ hz]

theorem signed_amplitude_parts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α θ : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2) (hθ : 0 < θ) {I : Set ℝ}
    (hI : MeasurableSet I) (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ)
    (hF : Measurable (uncurry F)) (hPred : ∀ q x n, q.1 ≤ x.1 → F q (n+Measure.dirac x) = F q n)
    (hint : (∫⁻ ω, (∫⁻ z, ‖signedAmplitudeField I F z (N ω)‖ₑ ∂intensity d α) ∂P) ≠ ∞) :
    let G := signedAmplitudeField I F
    let μ := intensity d α
    let V := signedAmplitudeMoment P N α F
    (∀ᵐ ω ∂P, compInt G μ (N ω) = compInt (lowPart G θ) μ (N ω) + compInt (highPart G θ) μ (N ω)) ∧
    (∫⁻ ω, ‖compInt (lowPart G θ) μ (N ω)‖ₑ ^ (2:ℕ) ∂P) ≤ ENNReal.ofReal (α/(2-α)*θ^(2-α))*V ∧
    (∫⁻ ω, ‖compInt (highPart G θ) μ (N ω)‖ₑ ∂P) ≤ 2*(ENNReal.ofReal (α/(α-1)*θ^(1-α))*V) := by
  let G := signedAmplitudeField I F
  let μ := intensity d α
  let V := signedAmplitudeMoment P N α F
  have hm := measurable_signedAmplitudeField hI hF
  have hpr := predictable_signedAmplitudeField I hPred
  let L := lowPart G θ
  let H := highPart G θ
  have hL := measurable_lowPart hm θ
  have hH := measurable_highPart hm θ
  have prL := isPredictableFun_lowPart hpr θ
  have prH := isPredictableFun_highPart hpr θ
  have hM := meckeOn_of_satisfiesMecke hN (univ : Set (Atom (Fin d → ℝ)))
  have hl (z n) : ‖L z n‖ₑ ≤ ‖G z n‖ₑ := by dsimp [L,lowPart]; split_ifs <;> simp
  have hh (z n) : ‖H z n‖ₑ ≤ ‖G z n‖ₑ := by dsimp [H,highPart]; split_ifs <;> simp
  have hli := ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun z => hl z (N ω))
  have hhi := ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun z => hh z (N ω))
  have hLb (z n) : |L z n| ≤ θ := by dsimp only [L,lowPart]; split_ifs <;> simp_all only [abs_zero,le_of_lt]
  have hlow := lintegral_compInt_sq_le_of_sigmaFinite hM hL hLb hθ.le prL hli
  have hhigh := lintegral_compInt_le hM hH (by simp) prH
  have e (z n) : L z n+H z n=G z n := by dsimp [L,H,lowPart,highPart]; split_ifs <;> simp
  have point : ∀ᵐ ω ∂P, compInt G μ (N ω) = compInt L μ (N ω) + compInt H μ (N ω) := by
    filter_upwards [ae_integrable_of_mecke hM hL (by simp) prL hli,ae_integrable_of_mecke hM hH (by simp) prH hhi] with ω h₁ h₂
    have he := compInt_add (G₁ := L) (G₂ := H) h₁.1 h₂.1 h₁.2 h₂.2
    simp_rw [e] at he
    exact he
  have hlo := lift_mark_bound (P := P) (α := α) (C := ENNReal.ofReal (α/(2-α)*θ^(2-α))) ENNReal.ofReal_ne_top
    (h := fun ω z => ‖L z (N ω)‖ₑ ^ (2:ℕ)) (v := fun ω s y => ENNReal.ofReal (|F (s,y) (N ω)|^α))
    (fun ω => (hL.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2)
    (fun ω s y => (signed_mark_threshold ha ha2 hθ I (F (s,y) (N ω))).1)
  have hup := lift_mark_bound (P := P) (α := α) (C := ENNReal.ofReal (α/(α-1)*θ^(1-α))) ENNReal.ofReal_ne_top
    (h := fun ω z => ‖H z (N ω)‖ₑ) (v := fun ω s y => ENNReal.ofReal (|F (s,y) (N ω)|^α))
    (fun ω => (hH.comp (measurable_id.prodMk measurable_const)).eNorm)
    (fun ω s y => (signed_mark_threshold ha ha2 hθ I (F (s,y) (N ω))).2)
  exact ⟨point,hlow.trans hlo,hhigh.trans (mul_le_mul_right hup _)⟩

theorem signed_amplitude_threshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α θ : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2) (hθ : 0 < θ) {I : Set ℝ}
    (hI : MeasurableSet I) (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ)
    (hF : Measurable (uncurry F)) (hPred : ∀ q x n, q.1 ≤ x.1 → F q (n+Measure.dirac x) = F q n)
    (hint : (∫⁻ ω, (∫⁻ z, ‖signedAmplitudeField I F z (N ω)‖ₑ ∂intensity d α) ∂P) ≠ ∞) :
    let V := signedAmplitudeMoment P N α F
    (∫⁻ ω, ‖compInt (signedAmplitudeField I F) (intensity d α) (N ω)‖ₑ ∂P) ≤
      (ENNReal.ofReal (α/(2-α)*θ^(2-α)) * V)^(1/2:ℝ) +
      2*(ENNReal.ofReal (α/(α-1)*θ^(1-α))*V) := by
  let G := signedAmplitudeField I F
  let μ := intensity d α
  let V := signedAmplitudeMoment P N α F
  have hL := measurable_lowPart (measurable_signedAmplitudeField hI hF) θ
  obtain ⟨point,hl,hh⟩ := signed_amplitude_parts hN ha ha2 hθ hI F hF hPred hint
  have hroot := lintegral_le_sqrt_lintegral_sq (P := P) (measurable_compInt_kernel N hL (μ := μ)).eNorm
  have hpt := point.mono (fun ω h => h ▸ eNorm_add_le ..)
  apply (lintegral_mono_ae hpt).trans
  rw [lintegral_add_left (measurable_compInt_kernel N hL).eNorm]
  exact add_le_add (hroot.trans (ENNReal.rpow_le_rpow hl (by norm_num))) hh

private lemma optimize_signed_threshold {α : ℝ} (ha : 1 < α) (ha2 : α < 2) {U V : ℝ≥0∞}
    (H : ∀ θ : ℝ, 0 < θ → U ≤ (ENNReal.ofReal (α/(2-α)*θ^(2-α))*V)^(1/2:ℝ) +
      2*(ENNReal.ofReal (α/(α-1)*θ^(1-α))*V)) :
    U ≤ ENNReal.ofReal (Real.sqrt (α/(2-α)) + 2*α/(α-1)) * V^(1/α) := by
  have ha0 := zero_lt_one.trans ha
  have hA : 0 < α/(2-α) := div_pos ha0 (sub_pos.mpr ha2)
  have hB : 0 < α/(α-1) := div_pos ha0 (sub_pos.mpr ha)
  have hc : 0 < Real.sqrt (α/(2-α))+2*α/(α-1) := by positivity [sub_pos.mpr ha]
  rcases eq_or_ne V ∞ with rfl|hfin
  · rw [ENNReal.top_rpow_of_pos (one_div_pos.mpr ha0),ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    exact le_top
  rcases eq_or_ne V 0 with rfl|h0
  · simpa only [mul_zero,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2:ℝ)),
      add_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr ha0)] using H 1 zero_lt_one
  let θ := V.toReal^(1/α)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (ENNReal.toReal_pos h0 hfin) _
  have hp : θ^α = V.toReal := by
    dsimp only [θ]
    rw [← Real.rpow_mul ENNReal.toReal_nonneg,one_div_mul_cancel ha0.ne',Real.rpow_one]
  have e : ENNReal.ofReal (θ^α) = V := by rw [hp,ENNReal.ofReal_toReal hfin]
  have eθ : ENNReal.ofReal θ = V^(1/α) := by
    rw [← ENNReal.ofReal_toReal hfin,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr ha0).le]
  have lo : ENNReal.ofReal (α/(2-α)*θ^(2-α))*V = ENNReal.ofReal (α/(2-α)*θ^2) := by
    rw [← e,← ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hθ.le _)),
      mul_assoc,← Real.rpow_add hθ,sub_add_cancel,Real.rpow_two]
  have hi : ENNReal.ofReal (α/(α-1)*θ^(1-α))*V = ENNReal.ofReal (α/(α-1)*θ) := by
    rw [← e,← ENNReal.ofReal_mul (mul_nonneg hB.le (Real.rpow_nonneg hθ.le _)),
      mul_assoc,← Real.rpow_add hθ,sub_add_cancel,Real.rpow_one]
  apply (H θ hθ).trans_eq
  rw [lo,hi,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
    Real.sqrt_mul hA.le,Real.sqrt_sq hθ.le,← eθ]
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hc.le]
  exact congrArg ENNReal.ofReal (by ring)

/-- Appendix A.1, with the manuscript's explicit constant, for arbitrary signed predictable
fields and arbitrary Borel mark sets including unbounded mark bands. -/
theorem signed_amplitude_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2) {I : Set ℝ}
    (hI : MeasurableSet I) (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ)
    (hF : Measurable (uncurry F)) (hPred : ∀ q x n, q.1 ≤ x.1 → F q (n+Measure.dirac x) = F q n)
    (hint : (∫⁻ ω, (∫⁻ z, ‖signedAmplitudeField I F z (N ω)‖ₑ ∂intensity d α) ∂P) ≠ ∞) :
    (∫⁻ ω, ‖compInt (signedAmplitudeField I F) (intensity d α) (N ω)‖ₑ ∂P) ≤
      ENNReal.ofReal (Real.sqrt (α/(2-α)) + 2*α/(α-1)) * (signedAmplitudeMoment P N α F)^(1/α) :=
  optimize_signed_threshold ha ha2 (fun _θ hθ => signed_amplitude_threshold hN ha ha2 hθ hI F hF hPred hint)

end StablePAM.SectionFour
