import StablePAM.Windows.NonlinearWindowMoment
import StablePAM.Auxiliary.SignedAmplitude

/-! Manuscript Lemma 3.2 for the actual field and the deterministic convolution on the same noise. -/
open MeasureTheory ProbabilityTheory Set Function ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α p β a b R t : ℝ}

noncomputable def nonlinearRemainderConstant (d : ℕ) (α p t : ℝ) : ℝ :=
  (Real.sqrt (α/(2-α))+2*α/(α-1)) * ((2:ℝ)^d*t)^(1/α) * criticalRateConstant d α p t

theorem nonlinearRemainderConstant_nonneg (hα : 1 < α) (ht : 0 ≤ t) :
    0 ≤ nonlinearRemainderConstant d α p t := by
  have hk : 0 ≤ criticalRateConstant d α p t := ENNReal.toReal_nonneg
  unfold nonlinearRemainderConstant
  positivity [zero_lt_one.trans hα,sub_pos.mpr hα]

/-- The normalized compensated integral of the signed predictable field Φ(u−1), for all R>0
and a uniform constant independent of the cutoffs and β. -/
theorem nonlinear_window_remainder_lintegral (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ ω, ‖compInt (nonlinearWindowMark d α β a b R t) (intensity d α) (N ω)‖ₑ ∂P) ≤
      ENNReal.ofReal (nonlinearRemainderConstant d α p t * (β+(α*β^α*Real.log b)^(1/α))) := by
  let F := nonlinearWindowField d α β a b R t
  let V := signedAmplitudeMoment P N α F
  let J := Real.sqrt (α/(2-α))+2*α/(α-1)
  let T := (2:ℝ)^d*t
  let K := criticalRateConstant d α p t
  let B := β+(α*β^α*Real.log b)^(1/α)
  have hα0 := zero_lt_one.trans hα
  have hJ : 0 ≤ J := by dsimp [J]; positivity [sub_pos.mpr hα]
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA := signed_amplitude_bound hN hα (hp.trans hp2) measurableSet_Ioc F
    measurable_nonlinearWindowField nonlinearWindowField_add_dirac
    (nonlinearWindowMark_integrable hN hα hβ ha (ha1.trans hb) hR ht)
  have hv : V ≤ ENNReal.ofReal T * (ENNReal.ofReal (K*B))^α :=
    nonlinearWindowField_moment hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog hR ht
  apply hA.trans
  apply (mul_le_mul' (le_refl (ENNReal.ofReal J)) (ENNReal.rpow_le_rpow hv (one_div_nonneg.mpr hα0.le))).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le),←ENNReal.rpow_mul,
    mul_one_div_cancel hα0.ne',ENNReal.rpow_one,ENNReal.ofReal_rpow_of_nonneg hT (one_div_nonneg.mpr hα0.le),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hT _),←ENNReal.ofReal_mul hJ]
  exact congrArg ENNReal.ofReal (by dsimp only [nonlinearRemainderConstant,J,T,K,B]; ring)

/-- The same-noise form of Lemma 3.2. Its endpoints are the actual cutoff field and the
linear finite-band stable integral evaluated at that same Poisson configuration. -/
theorem same_noise_nonlinear_remainder (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫ ω, |compensatedM α β a b R t t (N ω) - detMarkIntegral α (heatStableAmplitude d α R t) (Ioc a b) (N ω)| ∂P) ≤
      nonlinearRemainderConstant d α p t * (β+(α*β^α*Real.log b)^(1/α)) := by
  let X := fun ω => compensatedM α β a b R t t (N ω) - detMarkIntegral α (heatStableAmplitude d α R t) (Ioc a b) (N ω)
  let B := β+(α*β^α*Real.log b)^(1/α)
  have hX : Measurable X := measurable_compensatedM.sub (measurable_detMarkIntegral measurable_heatStableAmplitude measurableSet_Ioc)
  have h := nonlinear_window_remainder_lintegral hN hd hα hp hp2 hpd hβ hβ1 ha ha1 hb hlog hR ht
  have he := ae_nonlinearWindowMark_eq_difference hN hα hβ ha (ha1.trans hb) hR ht
  have hh : (∫⁻ ω, ENNReal.ofReal (|X ω|) ∂P) ≤ ENNReal.ofReal (nonlinearRemainderConstant d α p t*B) :=
    (lintegral_congr_ae (he.mono fun ω hω => by
      change ENNReal.ofReal |X ω| = ‖compInt _ _ _‖ₑ
      rw [hω,Real.eNorm_eq_ofReal_abs])).trans_le h
  have hB : 0 ≤ B := by dsimp [B]; positivity [zero_lt_one.trans hα,Real.log_nonneg hb]
  change (∫ ω, |X ω| ∂P) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg (X ω)) hX.norm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal
    (mul_nonneg (nonlinearRemainderConstant_nonneg hα ht) hB))

end StablePAM.SectionFour
