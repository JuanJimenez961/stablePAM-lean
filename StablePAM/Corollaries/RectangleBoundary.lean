import StablePAM.Corollaries.RectangleHeatLayer
import StablePAM.Windows.SameNoiseBoundary
import StablePAM.Noise.SharpNoiseCutoff

/-! The same-noise boundary and discarded-mark estimates for a scaled rectangular window. -/
open MeasureTheory ProbabilityTheory Set Function Filter ENNReal
namespace StablePAM.SectionFour
open WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α R t a : ℝ}

theorem rectangle_kernel_difference_alpha (l u : Fin d → ℝ) (hul : l ≤ u) (hd : 1 ≤ d) {α R t : ℝ} (ha : 1 ≤ α) (hR : 0 < R) (ht : 0 < t) :
    (∫⁻ q, ENNReal.ofReal (|rectangleHeatAmplitude l u α R t q-rectangleSharpAmplitude l u α R t q|^α)) ≤
      ENNReal.ofReal ((2*rectangleFaces l u*Real.sqrt (2/Real.pi))*t*Real.sqrt t/R) := by
  let Q := scaledRectangle l u R
  let k := R^(-(d:ℝ)/α)
  let C := 2*rectangleFaces l u*Real.sqrt (2/Real.pi)
  have hf := rectangleFaces_nonneg hul
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hα := zero_lt_one.trans_le ha
  have hkpow : k^α = (R^d)⁻¹ := by
    rw [show k^α = (R^(-(d:ℝ)/α))^α from rfl,← Real.rpow_mul hR.le,div_mul_cancel₀ _ hα.ne',
      Real.rpow_neg hR.le,Real.rpow_natCast]
  let H := rectangleHeatAmplitude l u α R t
  let B := rectangleSharpAmplitude l u α R t
  have hm : Measurable fun q => ENNReal.ofReal (|H q-B q|^α) := ((continuous_abs.measurable.comp
    ((measurable_rectangleHeatAmplitude l u (d := d) (α := α) (R := R) (t := t)).sub (measurable_rectangleSharpAmplitude l u))).pow_const α).ennreal_ofReal
  let D := C*Real.sqrt t/R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsp (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|H (s,y)-B (s,y)|^α)) ≤ ENNReal.ofReal D := by
    let φ := fun y => (phi (rectangleMeasure l u R) t s y).toReal
    let χ := Q.indicator (fun _ => (1:ℝ))
    have hb (y : Fin d → ℝ) : B (s,y) = k*χ y := by
      by_cases hy : y ∈ Q <;> simp [B,rectangleSharpAmplitude,k,χ,Q,mem_prod,hs,hy,show 0 < s from hs.1,show s < t from hs.2] at *
    have hh (y : Fin d → ℝ) : H (s,y) = k*φ y := by
      simp only [H,rectangleHeatAmplitude,ite_eq_left hs,k,φ]
    have hpoint (y : Fin d → ℝ) : ENNReal.ofReal (|H (s,y)-B (s,y)|^α) ≤
        ENNReal.ofReal (k^α)*ENNReal.ofReal |φ y-χ y| := by
      have hp : φ y ≤ 1 := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (rectangle_phi_le_one l u hs.2 y)
      have hp0 : 0 ≤ φ y := ENNReal.toReal_nonneg
      have hdif : |φ y-χ y| ≤ 1 := by
        by_cases hy : y ∈ Q
        · rw [show χ y = 1 from indicator_of_mem hy _]; exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [show χ y = 0 from indicator_of_notMem hy _,sub_zero,abs_of_nonneg hp0]; exact hp
      rw [hh,hb,← mul_sub,abs_mul,abs_of_nonneg hk,Real.mul_rpow hk (abs_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg hk _)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one (abs_nonneg _) hdif ha))
    have hl : (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|H (s,y)-B (s,y)|^α)) ≤
        ENNReal.ofReal (k^α)*ENNReal.ofReal (C*R^(d-1)*Real.sqrt (t-s)) := (lintegral_mono hpoint).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (rectangle_heat_layer l u hul hR hs.2))
    apply hl.trans
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk _),hkpow]
    apply ENNReal.ofReal_le_ofReal
    have hpow : R^(d-1)*R = R^d := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp [pow_succ]
    dsimp only [D]
    change (R^d)⁻¹*(C*R^(d-1)*Real.sqrt (t-s)) ≤ C*Real.sqrt t/R
    rw [inv_mul_eq_div,div_le_div_iff₀ (pow_pos hR _) hR]
    calc
      _ = C*Real.sqrt (t-s)*R^d := by rw [← hpow]; ring
      _ ≤ _ := by gcongr; linarith [hs.1]
  change (∫⁻ q, ENNReal.ofReal (|H q-B q|^α) ∂((volume : Measure ℝ).prod volume)) ≤ _
  rw [lintegral_prod _ hm.aemeasurable]
  apply (lintegral_mono (g := (Ioo 0 t).indicator fun _ => ENNReal.ofReal D) ?_).trans_eq
  · rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,sub_zero,← ENNReal.ofReal_mul hD]
    congr 1; dsimp [D,C]; ring
  · intro s
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]; exact hsp s hs
    · have hn : ¬(0 < s ∧ s < t) := hs
      have hzero (y : Fin d → ℝ) : B (s,y) = 0 := by
        unfold B rectangleSharpAmplitude
        exact indicator_of_notMem (show (s,y) ∉ (Ioo 0 t) ×ˢ Q from fun h => hs h.1) _
      simp only [H,rectangleHeatAmplitude,ite_eq_right hs,hzero,sub_zero,abs_zero,Real.zero_rpow hα.ne',
        ENNReal.ofReal_zero,lintegral_zero,indicator_of_notMem hs,le_rfl]

theorem same_noise_rectangle_boundary (l u : Fin d → ℝ) (hl : l ≤ u) (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (ha : 1 < α) (ha2 : α < 2) (hcut : 0 < a) (hR : 0 < R) (ht : 0 < t)
    {I : Set ℝ} (hI : MeasurableSet I) (hIs : I ⊆ Ioi a) :
    (∫ ω, |detMarkIntegral α (rectangleHeatAmplitude l u α R t) I (N ω) -
            detMarkIntegral α (rectangleSharpAmplitude l u α R t) I (N ω)| ∂P) ≤
      ((Real.sqrt (α/(2-α))+2*α/(α-1))*((2*rectangleFaces l u*Real.sqrt (2/Real.pi))*t*Real.sqrt t)^(1/α)) *
      R^(-1/α) := by
  let H := rectangleHeatAmplitude l u α R t
  let B := rectangleSharpAmplitude l u α R t
  let g := fun q => H q-B q
  let A := 2*rectangleFaces l u*Real.sqrt (2/Real.pi)*t*Real.sqrt t
  let C := Real.sqrt (α/(2-α))+2*α/(α-1)
  have hα := zero_lt_one.trans ha
  have hmH : Measurable H := measurable_rectangleHeatAmplitude l u
  have hmB : Measurable B := measurable_rectangleSharpAmplitude l u
  have hm : Measurable g := hmH.sub hmB
  have hiH : Integrable H := integrable_rectangleHeat l u hl hR ht.le
  have hiB : Integrable B := by simpa only [Real.rpow_one] using integrable_rectangleSharp_rpow (α := α) l u hl hR ht.le zero_lt_one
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
  have hface := rectangleFaces_nonneg hl
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hαinv := one_div_pos.mpr hα
  have hbound := he.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (rectangle_kernel_difference_alpha l u hl hd ha.le hR ht) hαinv.le))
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

theorem rectangleSharp_tail_bound (l u : Fin d → ℝ) (hl : l ≤ u) (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    (hR : 0 < R) (ht : 0 ≤ t) {b : ℝ} (hb : 0 < b) :
    (∫ ω, |detMarkIntegral α (rectangleSharpAmplitude l u α R t) (Ioi b) (N ω)| ∂P) ≤
      (2*(α/(α-1))*(rectangleVolume l u)*t)*(R^((d:ℝ)/α)/b)^(α-1) := by
  let B := rectangleSharpAmplitude l u α R t
  let k := R^(-(d:ℝ)/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hα := zero_lt_one.trans ha
  have hvol0 := rectangleVolume_nonneg l u hl
  have hm : Measurable B := measurable_rectangleSharpAmplitude l u
  have hi : Integrable B := by simpa only [Real.rpow_one] using integrable_rectangleSharp_rpow (α := α) l u hl hR ht zero_lt_one
  have hI := detMarkIntegral_integrable hm measurableSet_Ioi hN (integrable_markAmplitude hi (integrable_mark_above ha hb))
  have H := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G := fun w _ => markAmplitude B (Ioi b) w) ((measurable_markAmplitude hm measurableSet_Ioi).comp measurable_fst)
    (fun _ _ h => (h trivial).elim) (fun _ _ _ _ => rfl)
  simp only [lintegral_const,measure_univ,mul_one] at H
  have he := lintegral_markAmplitude_power hm measurableSet_Ioi (Ioi_subset_Ioi hb.le)
    (rectangleSharpAmplitude_nonneg l u hR.le) (show 0 < (1:ℝ) by norm_num) α
  simp only [ENNReal.rpow_one,Real.rpow_one] at he
  rw [he,lintegral_levy_large_one ha hb] at H
  have hvol : (∫⁻ q, ENNReal.ofReal (B q)) = ENNReal.ofReal (k*(R^d*rectangleVolume l u)*t) := by
    simpa only [Real.rpow_one] using rectangleSharp_integral (α := α) l u hl hR ht (p := 1) zero_lt_one
  rw [hvol] at H
  have hfac : R^(-(d:ℝ)/α)*R^d = (R^((d:ℝ)/α))^(α-1) := by
    rw [← Real.rpow_natCast R d,← Real.rpow_add hR,← Real.rpow_mul hR.le]; congr 1; field_simp; ring
  have hbpow : b^(1-α) = (b^(α-1))⁻¹ := by rw [← Real.rpow_neg hb.le]; congr 1; ring
  have hright : (2:ℝ≥0∞)*(ENNReal.ofReal (k*(R^d*rectangleVolume l u)*t)*ENNReal.ofReal (α/(α-1)*b^(1-α))) =
      ENNReal.ofReal ((2*(α/(α-1))*(rectangleVolume l u)*t)*(R^((d:ℝ)/α)/b)^(α-1)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    congr 1; dsimp only [k]
    rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hb.le,hbpow]
    linear_combination (norm := ring_nf) (2*(α/(α-1))*(rectangleVolume l u)*t*(b^(α-1))⁻¹)*hfac
  have habs : ENNReal.ofReal (∫ ω, |detMarkIntegral α B (Ioi b) (N ω)| ∂P) =
      ∫⁻ ω, ‖detMarkIntegral α B (Ioi b) (N ω)‖ₑ ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _ => abs_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity [sub_pos.mpr ha])).mp
  rw [habs]
  exact H.trans_eq hright

end StablePAM.SectionFour
