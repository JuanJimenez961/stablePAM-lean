import StablePAM.Corollaries.RectangleNonlinearField

/-! Uniform critical moment and common-noise nonlinear error for a rectangular window. -/
open MeasureTheory ProbabilityTheory Set Function Filter ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} (l u : Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α p β a b R t : ℝ}

theorem measurable_rectangleCutoffAverage : Measurable fun ω => rectangleCutoffAverage l u α β a b R t (N ω) := by
  have h := (measurable_cutoffSol (α := α) (β := β) (a := a) (b := b) (N := N)).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((t,v.2),v.1))
  exact measurable_const.mul ((h.ennreal_toReal.sub measurable_const).stronglyMeasurable.integral_prod_right'.measurable)

private lemma rectangleNonlinearField_at (hR : 0 < R) (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (q : SpaceTime d) :
    (∫⁻ ω, ENNReal.ofReal (|rectangleNonlinearField l u α β a b R t q (N ω)|^α) ∂P) ≤
      ENNReal.ofReal (rectangleHeatAmplitude l u α R t q ^ α) *
        (ENNReal.ofReal (criticalRateConstant d α p t*(β+(α*β^α*Real.log b)^(1/α))))^α := by
  have hα0 := zero_lt_one.trans hα
  by_cases hs : q.1 ∈ Ioo 0 t
  · let U := fun ω => (cutoffSol α β a b (N ω) q).toReal - 1
    let A := rectangleHeatAmplitude l u α R t q
    have hA : 0 ≤ A := rectangleHeatAmplitude_nonneg l u hR.le q
    have hm : Measurable U := ((measurable_cutoffSol.comp (measurable_const.prodMk measurable_id :
      Measurable fun ω : Ω => (q,ω))).ennreal_toReal).sub measurable_const
    have he : (∫⁻ ω, ENNReal.ofReal (|rectangleNonlinearField l u α β a b R t q (N ω)|^α) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (A^α)*‖U ω‖ₑ^α ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_finitize_eq hN] with ω hω
      unfold rectangleNonlinearField profileVersion
      rw [hω]
      change ENNReal.ofReal (|A*U ω|^α) = _
      rw [abs_mul,abs_of_nonneg hA,Real.mul_rpow hA (abs_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg hA _),
        Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
    rw [he,lintegral_const_mul _ (hm.eNorm.pow_const α)]
    have H := critical_field_centered_explicit hN hα hp hp2 hd t (hs.1.le.trans hs.2.le) hβ hβ1 ha ha1 hb hlog q hs.1.le hs.2.le
    change eLpNorm U (ENNReal.ofReal α) P ≤ _ at H
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
        hm.aestronglyMeasurable,ENNReal.toReal_ofReal hα0.le] at H
    have hh := ENNReal.rpow_le_rpow H hα0.le
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hα0.ne',ENNReal.rpow_one] at hh
    exact mul_le_mul' le_rfl hh
  · simp [rectangleNonlinearField,rectangleHeatAmplitude,hs,Real.zero_rpow hα0.ne']

attribute [local irreducible] rectangleNonlinearField

theorem rectangleNonlinearField_moment (hN : SatisfiesMecke N P (intensity d α)) (hl : l ≤ u)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ ω, ∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|rectangleNonlinearField l u α β a b R t (s,y) (N ω)|^α) ∂volume ∂volume ∂P) ≤
      ENNReal.ofReal (rectangleVolume l u*t) * (ENNReal.ofReal (criticalRateConstant d α p t*(β+(α*β^α*Real.log b)^(1/α))))^α := by
  let F := rectangleNonlinearField l u α β a b R t
  let G := fun (ω : Ω) (q : SpaceTime d) => ENNReal.ofReal (|F q (N ω)|^α)
  let A := fun q => ENNReal.ofReal (rectangleHeatAmplitude l u α R t q ^ α)
  let C := (ENNReal.ofReal (criticalRateConstant d α p t*(β+(α*β^α*Real.log b)^(1/α))))^α
  have hfm : Measurable (uncurry F) := measurable_rectangleNonlinearField l u (d := d) (α := α) (β := β) (a := a) (b := b) (R := R) (t := t)
  have hpr : Measurable (fun v : Ω × SpaceTime d => (v.2,N v.1)) :=
    measurable_snd.prodMk (N.measurable.comp measurable_fst)
  have hf := hfm.comp hpr
  have hm : Measurable (uncurry G) := (hf.norm.pow_const α).ennreal_ofReal
  have he (ω : Ω) : (∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, G ω (s,y)) = ∫⁻ q : SpaceTime d, G ω q :=
    (lintegral_prod (G ω) (μ := volume) (ν := volume) (hm.comp (measurable_const.prodMk measurable_id : Measurable fun q : SpaceTime d => (ω,q))).aemeasurable).symm
  change (∫⁻ ω, ∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, G ω (s,y) ∂volume ∂volume ∂P) ≤ _
  rw [lintegral_congr he]
  rw [lintegral_lintegral_swap (μ := P) (ν := (volume : Measure (SpaceTime d))) (f := G) hm.aemeasurable]
  calc
    _ ≤ ∫⁻ q, A q*C := lintegral_mono fun q => rectangleNonlinearField_at l u (t := t) hR hN hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog q
    _ = (∫⁻ q, A q)*C := lintegral_mul_const _ ((measurable_rectangleHeatAmplitude l u).pow_const α).ennreal_ofReal
    _ ≤ _ := mul_le_mul' (rectangleHeat_alpha l u hl hR ht hα.le) le_rfl

noncomputable def rectangleRemainderConstant (α p t : ℝ) : ℝ :=
  (Real.sqrt (α/(2-α))+2*α/(α-1)) * (rectangleVolume l u*t)^(1/α) * criticalRateConstant d α p t

theorem rectangleRemainderConstant_nonneg (hl : l ≤ u) (hα : 1 < α) (ht : 0 ≤ t) :
    0 ≤ rectangleRemainderConstant l u α p t := by
  have hk : 0 ≤ criticalRateConstant d α p t := ENNReal.toReal_nonneg
  have hv := rectangleVolume_nonneg l u hl
  unfold rectangleRemainderConstant
  positivity [zero_lt_one.trans hα,sub_pos.mpr hα]

/-- The normalized compensated integral of the signed predictable field Φ(u−1), for all R>0
and a uniform constant independent of the cutoffs and β. -/
theorem rectangle_remainder_lintegral (hN : SatisfiesMecke N P (intensity d α)) (hl : l ≤ u)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ ω, ‖compInt (signedAmplitudeField (Ioc a b) (rectangleNonlinearField l u α β a b R t)) (intensity d α) (N ω)‖ₑ ∂P) ≤
      ENNReal.ofReal (rectangleRemainderConstant l u α p t * (β+(α*β^α*Real.log b)^(1/α))) := by
  let F := rectangleNonlinearField l u α β a b R t
  let V := signedAmplitudeMoment P N α F
  let J := Real.sqrt (α/(2-α))+2*α/(α-1)
  let T := rectangleVolume l u*t
  let K := criticalRateConstant d α p t
  let B := β+(α*β^α*Real.log b)^(1/α)
  have hα0 := zero_lt_one.trans hα
  have hJ : 0 ≤ J := by dsimp [J]; positivity [sub_pos.mpr hα]
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := mul_nonneg (rectangleVolume_nonneg l u hl) ht
  have hA := signed_amplitude_bound hN hα (hp.trans hp2) measurableSet_Ioc F
    (measurable_rectangleNonlinearField l u) (rectangleNonlinearField_add_dirac l u)
    (rect_signed_mark_integrable l u hN hl hα hβ ha (ha1.trans hb) hR ht)
  have hv : V ≤ ENNReal.ofReal T * (ENNReal.ofReal (K*B))^α :=
    rectangleNonlinearField_moment l u hN hl hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog hR ht
  apply hA.trans
  apply (mul_le_mul' (le_refl (ENNReal.ofReal J)) (ENNReal.rpow_le_rpow hv (one_div_nonneg.mpr hα0.le))).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le),←ENNReal.rpow_mul,
    mul_one_div_cancel hα0.ne',ENNReal.rpow_one,ENNReal.ofReal_rpow_of_nonneg hT (one_div_nonneg.mpr hα0.le),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hT _),←ENNReal.ofReal_mul hJ]
  exact congrArg ENNReal.ofReal (by dsimp only [rectangleRemainderConstant,J,T,K,B]; ring)

/-- The same-noise form of Lemma 3.2. Its endpoints are the actual cutoff field and the
linear finite-band stable integral evaluated at that same Poisson configuration. -/
theorem rectangle_nonlinear_remainder (hN : SatisfiesMecke N P (intensity d α)) (hl : l ≤ u)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫ ω, |rectangleCutoffAverage l u α β a b R t (N ω) - detMarkIntegral α (rectangleHeatAmplitude l u α R t) (Ioc a b) (N ω)| ∂P) ≤
      rectangleRemainderConstant l u α p t * (β+(α*β^α*Real.log b)^(1/α)) := by
  let X := fun ω => rectangleCutoffAverage l u α β a b R t (N ω) - detMarkIntegral α (rectangleHeatAmplitude l u α R t) (Ioc a b) (N ω)
  let B := β+(α*β^α*Real.log b)^(1/α)
  have hX : Measurable X := (measurable_rectangleCutoffAverage l u).sub (measurable_detMarkIntegral (measurable_rectangleHeatAmplitude l u) measurableSet_Ioc)
  have h := rectangle_remainder_lintegral l u hN hl hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog hR ht
  have he := rect_signed_mark_identity l u hN hl hα hβ ha (ha1.trans hb) hR ht
  have hh : (∫⁻ ω, ENNReal.ofReal (|X ω|) ∂P) ≤ ENNReal.ofReal (rectangleRemainderConstant l u α p t*B) :=
    (lintegral_congr_ae (he.mono fun ω hω => by
      change ENNReal.ofReal |X ω| = ‖compInt _ _ _‖ₑ
      rw [hω,Real.eNorm_eq_ofReal_abs])).trans_le h
  have hB : 0 ≤ B := by dsimp [B]; positivity [zero_lt_one.trans hα,Real.log_nonneg hb]
  change (∫ ω, |X ω| ∂P) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg (X ω)) hX.norm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal
    (mul_nonneg (rectangleRemainderConstant_nonneg l u hl hα ht) hB))

end StablePAM.SectionFour
