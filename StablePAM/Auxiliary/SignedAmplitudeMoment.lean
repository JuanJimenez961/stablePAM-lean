import StablePAM.Auxiliary.SignedAmplitude

/-! Appendix A.2 for the q-th moment of a signed predictable stable amplitude. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM.SectionFour

private lemma signed_high_mark_q {α q θ : ℝ} (ha : 1 < α) (hq : 0 < q) (hqa : q < α)
    (hθ : 0 < θ) (I : Set ℝ) (f : ℝ) :
    (∫⁻ z, ‖if |signedMark I f z| ≤ θ then 0 else signedMark I f z‖ₑ ^ q ∂levyMeasure α) ≤
      ENNReal.ofReal (α/(α-q)*θ^(q-α)) * ENNReal.ofReal (|f|^α) := by
  classical
  have ha0 := zero_lt_one.trans ha
  by_cases ef : f=0
  · simp [ef,signedMark,Real.zero_rpow ha0.ne',ENNReal.zero_rpow_of_pos hq,hθ.le]
  let c := |f|
  have hc : 0 < c := abs_pos.mpr ef
  let W := (Ioi θ).indicator (fun z : ℝ => ENNReal.ofReal (z^q))
  have hm : Measurable W := (measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioi
  have hw : (∫⁻ z, W z ∂levyMeasure α) = ENNReal.ofReal (α/(α-q)*θ^(q-α)) := by
    have e := lintegral_indicator_rpow_levyMeasure ha0.le 1 q (measurableSet_Ioi (a := θ)) (fun z hz => hθ.trans hz)
    simp only [one_mul,mul_one] at e
    have hex : q-1-α < -1 := by linarith
    have hi := (integrableOn_Ioi_rpow_of_lt hex hθ).const_mul α
    change (∫⁻ z, (Ioi θ).indicator _ z ∂levyMeasure α) = _
    rw [e,← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono
      fun z hz => mul_nonneg ha0.le (Real.rpow_nonneg (hθ.trans hz).le _)),integral_const_mul,integral_Ioi_rpow_of_lt hex hθ,
      show q-1-α+1=q-α by ring]
    congr 1
    field_simp [sub_ne_zero.mpr hqa.ne,sub_ne_zero.mpr hqa.ne']; ring
  calc
    _ ≤ ∫⁻ z, W (c*z) ∂levyMeasure α := by
      apply lintegral_mono_ae
      filter_upwards [ae_pos_levyMeasure α] with z hz
      by_cases hI : z ∈ I
      · rw [signedMark,indicator_of_mem hI,abs_mul,abs_of_pos hz]
        change ‖if c*z ≤ θ then 0 else f*z‖ₑ ^ q ≤ _
        by_cases h : c*z ≤ θ
        · simp [h,ENNReal.zero_rpow_of_pos hq]
        · dsimp only [W]
          rw [ite_eq_right h,indicator_of_mem (show c*z ∈ Ioi θ from lt_of_not_ge h),
            Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos hz,ENNReal.ofReal_rpow_of_nonneg (mul_pos hc hz).le hq.le]
      · simp [signedMark,indicator_of_notMem hI,ENNReal.zero_rpow_of_pos hq]
    _ = ∫⁻ z, W z ∂(levyMeasure α).map (c*·) := (lintegral_map hm (measurable_const.mul measurable_id : Measurable (c*·))).symm
    _ = _ := by rw [map_mul_levyMeasure ha0.le hc,lintegral_smul_measure,smul_eq_mul,hw,mul_comm]

noncomputable def signedAmplitudeB (q : ℝ) : ℝ := q*(2^q/(2-q)+2^(q+1)/(q-1))

noncomputable def signedAmplitudeQConstant (α q : ℝ) : ℝ :=
  Real.sqrt (α/(2-α)) + (signedAmplitudeB q*(α/(α-q)))^(1/q)

set_option maxHeartbeats 700000 in
theorem signed_amplitude_q_threshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α q θ : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2) (hq : 1 < q) (hqa : q < α)
    (hθ : 0 < θ) {I : Set ℝ} (hI : MeasurableSet I) (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ)
    (hF : Measurable (uncurry F)) (hPred : ∀ v z n, v.1 ≤ z.1 → F v (n+Measure.dirac z) = F v n)
    (hint : (∫⁻ ω, (∫⁻ z, ‖signedAmplitudeField I F z (N ω)‖ₑ ∂intensity d α) ∂P) ≠ ∞) :
    let V := signedAmplitudeMoment P N α F
    eLpNorm (fun ω => compInt (signedAmplitudeField I F) (intensity d α) (N ω)) (ENNReal.ofReal q) P ≤
      (ENNReal.ofReal (α/(2-α)*θ^(2-α))*V)^(1/2:ℝ) +
      (ENNReal.ofReal (signedAmplitudeB q) * (ENNReal.ofReal (α/(α-q)*θ^(q-α))*V))^(1/q) := by
  let G := signedAmplitudeField I F
  let μ := intensity d α
  let L := lowPart G θ
  let H := highPart G θ
  let J := fun (D : Atom (Fin d → ℝ) → Measure (Atom (Fin d → ℝ)) → ℝ) ω => compInt D μ (N ω)
  have hm := measurable_signedAmplitudeField hI hF
  have hH := measurable_highPart hm θ
  have hL := measurable_lowPart hm θ
  have prH := isPredictableFun_highPart (predictable_signedAmplitudeField I hPred) θ
  have hM := meckeOn_of_satisfiesMecke hN (univ : Set (Atom (Fin d → ℝ)))
  have hh (z n) : ‖H z n‖ₑ ≤ ‖G z n‖ₑ := by dsimp [H,highPart]; split_ifs <;> simp
  have hhi := ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun z => hh z (N ω))
  have hq0 := zero_lt_one.trans hq
  have hq2 := hqa.trans ha2
  have hpre := lintegral_compInt_rpow_le_of_sigmaFinite hM MeasurableSet.univ hH (by simp) prH hhi hq hq2
  have hmom := lift_mark_bound (P := P) (α := α) (C := ENNReal.ofReal (α/(α-q)*θ^(q-α))) ENNReal.ofReal_ne_top
    (h := fun ω z => ‖H z (N ω)‖ₑ ^ q) (v := fun ω s y => ENNReal.ofReal (|F (s,y) (N ω)|^α))
    (fun ω => (hH.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const q)
    (fun ω s y => signed_high_mark_q ha hq0 hqa hθ I (F (s,y) (N ω)))
  obtain ⟨split,low,_⟩ := signed_amplitude_parts hN ha ha2 hθ hI F hF hPred hint
  have hLo : eLpNorm (J L) (ENNReal.ofReal q) P ≤ (∫⁻ ω, ‖J L ω‖ₑ ^ (2:ℕ) ∂P)^(1/2:ℝ) := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := J L) (ENNReal.ofReal_le_ofReal hq2.le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : 0 < (2:ℝ))) ENNReal.ofReal_ne_top
      (measurable_compInt_kernel N hL (μ := μ)).aestronglyMeasurable] at h
    simpa only [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (2:ℝ)),ENNReal.rpow_two] using h
  have hHi : eLpNorm (J H) (ENNReal.ofReal q) P ≤ (ENNReal.ofReal (signedAmplitudeB q)*(ENNReal.ofReal (α/(α-q)*θ^(q-α))*signedAmplitudeMoment P N α F))^(1/q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
      (measurable_compInt_kernel N hH (μ := μ)).aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.rpow_le_rpow (hpre.trans (mul_le_mul_right hmom _)) (one_div_pos.mpr hq0).le
  change eLpNorm (J G) _ _ ≤ _
  have eqn : J G =ᵐ[P] J L+J H := split
  rw [eLpNorm_congr_ae eqn]
  have hq1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  apply (eLpNorm_add_le hq1).trans
  exact add_le_add (hLo.trans (ENNReal.rpow_le_rpow low (by norm_num))) hHi


private lemma selected_threshold_rpow {α p θ A : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hA : 0 ≤ A) :
    (ENNReal.ofReal (A*θ^(p-α))*ENNReal.ofReal (θ^α))^(1/p) = ENNReal.ofReal (A^(1/p)*θ) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg hθ.le _)),mul_assoc,← Real.rpow_add hθ,sub_add_cancel,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hθ.le _)) (one_div_pos.mpr hp).le,
    Real.mul_rpow hA (Real.rpow_nonneg hθ.le _),← Real.rpow_mul hθ.le,mul_one_div_cancel hp.ne',Real.rpow_one]

theorem signedAmplitudeB_pos {q : ℝ} (hq : 1 < q) (hq2 : q < 2) : 0 < signedAmplitudeB q := by
  unfold signedAmplitudeB
  positivity [zero_lt_one.trans hq,sub_pos.mpr hq2,sub_pos.mpr hq]

theorem signedAmplitudeQConstant_pos {α q : ℝ} (ha : 1 < α) (ha2 : α < 2) (hq : 1 < q) (hqa : q < α) :
    0 < signedAmplitudeQConstant α q := by
  unfold signedAmplitudeQConstant
  positivity [sub_pos.mpr ha2,zero_lt_one.trans ha,signedAmplitudeB_pos hq (hqa.trans ha2),sub_pos.mpr hqa]

/-- Appendix A.2 with the explicit compensated q-moment constant of this project. -/
theorem signed_amplitude_q_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α q : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2) (hq : 1 < q) (hqa : q < α)
    {I : Set ℝ} (hI : MeasurableSet I) (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ)
    (hF : Measurable (uncurry F)) (hPred : ∀ v z n, v.1 ≤ z.1 → F v (n+Measure.dirac z) = F v n)
    (hint : (∫⁻ ω, (∫⁻ z, ‖signedAmplitudeField I F z (N ω)‖ₑ ∂intensity d α) ∂P) ≠ ∞) :
    eLpNorm (fun ω => compInt (signedAmplitudeField I F) (intensity d α) (N ω)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (signedAmplitudeQConstant α q) * (signedAmplitudeMoment P N α F)^(1/α) := by
  let V := signedAmplitudeMoment P N α F
  let U := eLpNorm (fun ω => compInt (signedAmplitudeField I F) (intensity d α) (N ω)) (ENNReal.ofReal q) P
  let A := α/(2-α)
  let B := signedAmplitudeB q*(α/(α-q))
  have ha0 := zero_lt_one.trans ha
  have hq0 := zero_lt_one.trans hq
  have hA : 0 ≤ A := (div_pos ha0 (sub_pos.mpr ha2)).le
  have hBq := signedAmplitudeB_pos hq (hqa.trans ha2)
  have hB : 0 ≤ B := (mul_pos hBq (div_pos ha0 (sub_pos.mpr hqa))).le
  have hC := signedAmplitudeQConstant_pos ha ha2 hq hqa
  have H (θ : ℝ) (hθ : 0 < θ) : U ≤ (ENNReal.ofReal (A*θ^(2-α))*V)^(1/2:ℝ) + (ENNReal.ofReal (B*θ^(q-α))*V)^(1/q) := by
    have h := signed_amplitude_q_threshold hN ha ha2 hq hqa hθ hI F hF hPred hint
    dsimp only at h
    rw [← mul_assoc (ENNReal.ofReal (signedAmplitudeB q)),← ENNReal.ofReal_mul hBq.le,← mul_assoc (signedAmplitudeB q)] at h
    exact h
  change U ≤ _ * V^(1/α)
  by_cases hfin : V=∞
  · rw [hfin,ENNReal.top_rpow_of_pos (one_div_pos.mpr ha0),ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)]
    exact le_top
  by_cases h0 : V=0
  · have h := H 1 zero_lt_one
    simp only [h0,mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0),ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2:ℝ)),add_zero] at h
    simpa only [h0,ENNReal.zero_rpow_of_pos (one_div_pos.mpr ha0),mul_zero] using h
  let θ := V.toReal^(1/α)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (ENNReal.toReal_pos h0 hfin) _
  have e : ENNReal.ofReal (θ^α) = V := by
    dsimp only [θ]
    rw [← Real.rpow_mul ENNReal.toReal_nonneg,one_div_mul_cancel ha0.ne',Real.rpow_one,ENNReal.ofReal_toReal hfin]
  have eθ : ENNReal.ofReal θ = V^(1/α) := by
    rw [← ENNReal.ofReal_toReal hfin,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr ha0).le]
  apply (H θ hθ).trans_eq
  rw [← eθ,← e,selected_threshold_rpow (by norm_num : 0 < (2:ℝ)) hθ hA,
    selected_threshold_rpow hq0 hθ hB,← Real.sqrt_eq_rpow,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC.le,← add_mul]
  rfl

end StablePAM.SectionFour
