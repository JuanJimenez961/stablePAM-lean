import StablePAM.Windows.NonlinearWindowField
import StablePAM.Moments.CriticalRate
import StablePAM.Comparison.WindowClockDerivative

/-! The critical moment of the signed, heat-weighted nonlinear amplitude, uniformly in the radius. -/
open MeasureTheory ProbabilityTheory Set Function Filter ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α p β a b R t : ℝ}

theorem lintegral_heatStableAmplitude_alpha_le (hd : 1 ≤ d) (hα : 1 ≤ α) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ q, ENNReal.ofReal (heatStableAmplitude d α R t q ^ α)) ≤ ENNReal.ofReal ((2:ℝ)^d*t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatStableAmplitude_rpow hR hα)
    (ae_of_all _ fun q => Real.rpow_nonneg (heatStableAmplitude_nonneg q) _),integral_heatStableAmplitude_alpha hα hR]
  apply ENNReal.ofReal_le_ofReal
  let g := windowClockDensity d α R t
  let S := Ioo 0 t
  have hnn (s : ℝ) : 0 ≤ g s := by dsimp [g,windowClockDensity]; split_ifs <;> positivity
  have hub : ∀ᵐ s ∂volume.restrict S, g s ≤ (2:ℝ)^d :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => (windowClockDensity_bounds hd hα hR hs).2
  have hc := integrableOn_const (C := (2:ℝ)^d) (s := S) (μ := volume) (by simp [S])
  have hi : IntegrableOn g S := hc.mono' (windowClockDensity_measurable ..).aestronglyMeasurable
    (hub.mono fun s hs => (Real.norm_of_nonneg (hnn s)).le.trans hs)
  have he := integral_mono_ae hi hc hub
  simpa [S,g,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,ht,mul_comm] using he

private lemma nonlinearWindowField_at (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (q : SpaceTime d) :
    (∫⁻ ω, ENNReal.ofReal (|nonlinearWindowField d α β a b R t q (N ω)|^α) ∂P) ≤
      ENNReal.ofReal (heatStableAmplitude d α R t q ^ α) *
        (ENNReal.ofReal (criticalRateConstant d α p t*(β+(α*β^α*Real.log b)^(1/α))))^α := by
  have hα0 := zero_lt_one.trans hα
  by_cases hs : q.1 ∈ Ioo 0 t
  · let U := fun ω => (cutoffSol α β a b (N ω) q).toReal - 1
    let A := heatStableAmplitude d α R t q
    have hA : 0 ≤ A := heatStableAmplitude_nonneg q
    have hm : Measurable U := ((measurable_cutoffSol.comp (measurable_const.prodMk measurable_id :
      Measurable fun ω : Ω => (q,ω))).ennreal_toReal).sub measurable_const
    have he : (∫⁻ ω, ENNReal.ofReal (|nonlinearWindowField d α β a b R t q (N ω)|^α) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (A^α)*‖U ω‖ₑ^α ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_finitize_eq hN] with ω hω
      unfold nonlinearWindowField profileVersion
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
  · simp [nonlinearWindowField,heatStableAmplitude,hs,Real.zero_rpow hα0.ne']

attribute [local irreducible] nonlinearWindowField

theorem nonlinearWindowField_moment (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ ω, ∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|nonlinearWindowField d α β a b R t (s,y) (N ω)|^α) ∂volume ∂volume ∂P) ≤
      ENNReal.ofReal ((2:ℝ)^d*t) * (ENNReal.ofReal (criticalRateConstant d α p t*(β+(α*β^α*Real.log b)^(1/α))))^α := by
  let F := nonlinearWindowField d α β a b R t
  let G := fun (ω : Ω) (q : SpaceTime d) => ENNReal.ofReal (|F q (N ω)|^α)
  let A := fun q => ENNReal.ofReal (heatStableAmplitude d α R t q ^ α)
  let C := (ENNReal.ofReal (criticalRateConstant d α p t*(β+(α*β^α*Real.log b)^(1/α))))^α
  have hfm : Measurable (uncurry F) := measurable_nonlinearWindowField (d := d) (α := α) (β := β) (a := a) (b := b) (R := R) (t := t)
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
    _ ≤ ∫⁻ q, A q*C := lintegral_mono fun q => nonlinearWindowField_at (R := R) (t := t) hN hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog q
    _ = (∫⁻ q, A q)*C := lintegral_mul_const _ (measurable_heatStableAmplitude.pow_const α).ennreal_ofReal
    _ ≤ _ := mul_le_mul' (lintegral_heatStableAmplitude_alpha_le (R := R) (t := t) hd hα.le hR ht) le_rfl

end StablePAM.SectionFour
