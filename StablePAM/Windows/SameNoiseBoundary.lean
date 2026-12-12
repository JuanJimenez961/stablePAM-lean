import StablePAM.Windows.WindowNoiseBoundary
import StablePAM.Auxiliary.SignedAmplitude

/-! The cutoff boundary estimate of Lemma 3.3 on the actual common noise. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α R t a : ℝ}

/-- One bound covers the finite and infinite upper cutoffs in Lemma 3.3 and, more
generally, every measurable subset of the marks above the positive lower threshold. -/
theorem same_noise_boundary (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (ha : 1 < α) (ha2 : α < 2) (hcut : 0 < a) (hR : 0 < R) (ht : 0 < t)
    {I : Set ℝ} (hI : MeasurableSet I) (hIs : I ⊆ Ioi a) :
    (∫ ω, |detMarkIntegral α (heatStableAmplitude d α R t) I (N ω) -
            detMarkIntegral α (sharpStableAmplitude d α R t) I (N ω)| ∂P) ≤
      ((Real.sqrt (α/(2-α))+2*α/(α-1))*(((2:ℝ)^d*d*Real.sqrt (2/Real.pi))*t*Real.sqrt t)^(1/α)) *
      R^(-1/α) := by
  let H := heatStableAmplitude d α R t
  let B := sharpStableAmplitude d α R t
  let g := fun q => H q-B q
  let A := (2:ℝ)^d*d*Real.sqrt (2/Real.pi)*t*Real.sqrt t
  let C := Real.sqrt (α/(2-α))+2*α/(α-1)
  have hα := zero_lt_one.trans ha
  have hmH : Measurable H := measurable_heatStableAmplitude
  have hmB : Measurable B := measurable_sharpStableAmplitude
  have hm : Measurable g := hmH.sub hmB
  have hiH : Integrable H := by simpa only [Real.rpow_one] using integrable_heatStableAmplitude_rpow (d := d) (α := α) (t := t) hR (le_refl (1:ℝ))
  have hiB : Integrable B := by simpa only [Real.rpow_one] using integrable_sharpStableAmplitude_rpow (d := d) (t := t) hα hR zero_lt_one
  have hiI : Integrable (I.indicator id) (levyMeasure α) := (integrable_indicator_iff hI).mpr
    (((integrable_indicator_iff measurableSet_Ioi).mp (integrable_mark_above ha hcut)).mono_set hIs)
  have hi := integrable_markAmplitude (hiH.sub hiB) hiI
  let F := fun (q : SpaceTime d) (_ : Measure (Atom (Fin d → ℝ))) => g q
  have hrow (w : Atom (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) :
      signedAmplitudeField I F w n = markAmplitude g I w := by
    by_cases h : w.2.2 ∈ I <;> simp [F,signedAmplitudeField,signedMark,markAmplitude,h]
  have hF : Measurable (uncurry F) := hm.comp measurable_fst
  have he := signed_amplitude_bound hN ha ha2 hI F hF (fun _ _ _ _ => rfl)
    (by simp only [hrow,lintegral_const,measure_univ,mul_one]; exact hi.2.ne)
  have eV : signedAmplitudeMoment P N α F = ∫⁻ q, ENNReal.ofReal (|g q|^α) := by
    simp only [signedAmplitudeMoment,F,lintegral_const,measure_univ,mul_one]
    exact (lintegral_prod _ ((continuous_abs.measurable.comp hm).pow_const α).ennreal_ofReal.aemeasurable).symm
  rw [eV] at he
  have hC : 0 ≤ C := by dsimp [C]; positivity [sub_pos.mpr ha]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hαinv := one_div_pos.mpr hα
  have hbound := he.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (window_kernel_difference_alpha hd ha.le hR ht) hαinv.le))
  have hj : (∫⁻ ω, ‖detMarkIntegral α g I (N ω)‖ₑ ∂P) ≤ ENNReal.ofReal C*ENNReal.ofReal (A/R)^(1/α) := by
    simpa only [detMarkIntegral,show signedAmplitudeField I F = fun w _ => markAmplitude g I w from funext fun w => funext (hrow w)] using hbound
  have ej := ae_detMarkIntegral_sub hN hI hmH hmB (integrable_markAmplitude hiH hiI) (integrable_markAmplitude hiB hiI)
  rw [integral_congr_ae (ej.mono fun ω hω => congrArg abs hω)]
  have hiJ := detMarkIntegral_integrable hm hI hN hi
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity [hαinv])).mp
  rw [ofReal_integral_eq_lintegral_ofReal hiJ.abs (ae_of_all _ fun _ => abs_nonneg _)]
  simp only [← Real.eNorm_eq_ofReal_abs]
  apply hj.trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hA hR.le) hαinv.le,← ENNReal.ofReal_mul hC,
    Real.div_rpow hA hR.le,neg_div,Real.rpow_neg hR.le]
  congr 1; ring

end StablePAM.SectionFour
