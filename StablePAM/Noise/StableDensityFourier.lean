import StablePAM.Noise.StableAbsoluteDerivatives

/-! A smooth real-space density of the standard stable law, from its Fourier modes. -/
open MeasureTheory Filter Set
open scoped Topology
namespace StablePAM

private noncomputable def waveJet (μ : Measure ℝ) (n : ℕ) (x u : ℝ) : ℂ :=
  ((u:ℂ)*Complex.I)^n * stableFourierWave μ 1 u x

noncomputable def stableDensityJet (μ : Measure ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ u in Ioi 0, waveJet μ n x u

private lemma jet_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    Measurable (waveJet μ n x) := by
  unfold waveJet
  exact ((Complex.continuous_ofReal.measurable.mul measurable_const).pow_const n).mul (stableFourierWave_measurable ..)

private lemma jet_norm {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
    (n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖waveJet μ n x u‖ = u^n * Real.exp (-u^α) := by
  simp only [waveJet,norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu,mul_one,
    stableFourierWave_norm hμ zero_lt_one hu,Real.one_rpow,neg_one_mul]

private lemma jet_envelope_integrable {α : ℝ} (ha : 0 < α) (n : ℕ) :
    IntegrableOn (fun u : ℝ => u^n * Real.exp (-u^α)) (Ioi 0) := by
  simpa only [Real.rpow_natCast,neg_one_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (b := 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) ha zero_lt_one

private lemma jet_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
    (ha : 0 < α) (n : ℕ) (x : ℝ) : IntegrableOn (waveJet μ n x) (Ioi 0) :=
  (jet_envelope_integrable ha n).mono' (jet_measurable ..).aestronglyMeasurable
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun u hu => (jet_norm hμ n x hu.le).le)

theorem stableDensityJet_derivative {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
    (ha : 0 < α) (n : ℕ) (x : ℝ) :
    HasDerivAt (stableDensityJet μ n) (stableDensityJet μ (n+1) x) x := by
  have deriv (v u : ℝ) : HasDerivAt (waveJet μ n · u) (waveJet μ (n+1) v u) v := by
    apply ((stableFourierWave_spatial_derivative hμ zero_lt_one u v).const_mul (((u:ℂ)*Complex.I)^n)).congr_deriv
    simp [waveJet,pow_succ,mul_assoc]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0)) (F := waveJet μ n)
    (F' := waveJet μ (n+1)) (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall fun v => (jet_measurable ..).aestronglyMeasurable)
    (jet_integrable hμ ha n x) (jet_measurable ..).aestronglyMeasurable
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun u hu v _ => (jet_norm hμ _ v hu.le).le)
    (jet_envelope_integrable ha _) (ae_of_all _ fun u v _ => deriv v u)).2

theorem stableDensityJet_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hμ : IsStandardStableLaw α μ)
    (n : ℕ) (x : ℝ) :
    ‖stableDensityJet μ n x‖ ≤ ∫ u in Ioi 0, u^n * Real.exp (-u^α) := by
  apply (norm_integral_le_integral_norm _).trans_eq
  exact integral_congr_ae ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun u hu => jet_norm hμ n x hu.le)

private noncomputable def absoluteSlope (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ u in Ioi 0, (stableFourierWave μ 1 u x).im/u

private lemma absoluteSlope_derivative {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (x : ℝ) :
    HasDerivAt (absoluteSlope μ) (stableDensityJet μ 0 x).re x := by
  let W := fun v u => stableFourierWave μ 1 u v
  let F := fun v u => (W v u).im/u
  let D := fun v u => (W v u).re
  have e (v : ℝ) {u : ℝ} (hu : 0 < u) : HasDerivAt (F · u) (D v u) v := by
    apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt v (stableFourierWave_spatial_derivative hμ zero_lt_one u v)).div_const u).congr_deriv
    simp only [D,W,Complex.imCLM_apply,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,zero_add,add_zero]
    field_simp
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0)) (F := F) (F' := D) (bound := fun u : ℝ => u^(0:ℕ)*Real.exp (-u^α))
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall fun v =>
      ((Complex.continuous_im.measurable.comp (stableFourierWave_measurable μ 1 v)).div measurable_id).aestronglyMeasurable)
    (smoothedAbs_fourier_spatial hμ ha zero_lt_one x).1
    ((Complex.continuous_re.measurable.comp (stableFourierWave_measurable μ 1 x)).aestronglyMeasurable)
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun u hu v _ =>
      (Complex.abs_re_le_norm (W v u)).trans (by simpa only [waveJet,pow_zero,one_mul,W] using (jet_norm hμ 0 v hu.le).le))
    (jet_envelope_integrable (zero_lt_one.trans ha) 0)
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun u hu v _ => e v hu)).2
  apply H.congr_deriv
  have I := (jet_integrable hμ (zero_lt_one.trans ha) 0 x)
  simpa only [D,W,stableDensityJet,waveJet,pow_zero,one_mul,RCLike.re_eq_complex_re] using integral_re I

/-- The real density has the reflection dictated by the positive-characteristic-function convention. -/
noncomputable def stableDensity (μ : Measure ℝ) (y : ℝ) : ℝ :=
  (2*absoluteFourierConstant)⁻¹ * (stableDensityJet μ 0 (-y)).re


private lemma absoluteSlope_interval {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) {a b : ℝ} (hab : a < b) :
    absoluteSlope μ (-a) - absoluteSlope μ (-b) = (2*absoluteFourierConstant) * μ.real (Ioc a b) := by
  let A := absoluteFourierConstant
  let S := fun v y : ℝ => deriv (abs : ℝ → ℝ) (-v+y)
  have hLip : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
  obtain ⟨C,hC⟩ := exists_bounded_density_of_standardStableLaw hμ (zero_lt_one.trans ha)
  let : NullSingletonClass μ := ⟨fun z => le_antisymm ((hC {z}).trans (by simp)) bot_le⟩
  have hi (v : ℝ) : Integrable (S v) μ := (integrable_const (1:ℝ)).mono'
    ((measurable_deriv _).comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => norm_deriv_le_of_lipschitz hLip)
  have hH (v : ℝ) : absoluteSlope μ (-v) = A*∫ y, S v y ∂μ := by
    have h1 := (stableSmooth_space_derivative hμ ha hLip zero_lt_one (-v)).const_mul A
    exact (by simpa only [stableSmooth,smoothedAbs,absoluteSlope,one_mul,S] using (smoothedAbs_fourier_spatial hμ ha zero_lt_one (-v)).2.unique h1)
  rw [hH,hH,← mul_sub,← integral_sub (hi a) (hi b)]
  have eqn : (fun y => S a y - S b y) =ᵐ[μ] (Ioc a b).indicator (fun _ : ℝ => (2:ℝ)) := by
    filter_upwards [Measure.ae_ne μ a,Measure.ae_ne μ b] with y hya hyb
    dsimp only [S]
    rcases lt_or_gt_of_ne hya with h|h
    · rw [deriv_abs_neg (by linarith : -a+y<0),deriv_abs_neg (by linarith : -b+y<0),indicator_of_notMem (show y ∉ Ioc a b from fun e => e.1.not_gt h)]
      ring
    · rcases lt_or_gt_of_ne hyb with k|k
      · rw [deriv_abs_pos (by linarith : 0 < -a+y),deriv_abs_neg (by linarith : -b+y < 0),indicator_of_mem (show y ∈ Ioc a b from ⟨h,k.le⟩)]
        ring
      · rw [deriv_abs_pos (by linarith : 0 < -a+y),deriv_abs_pos (by linarith : 0 < -b+y),indicator_of_notMem (show y ∉ Ioc a b from fun e => k.not_ge e.2)]
        ring
  rw [integral_congr_ae eqn,integral_indicator_const _ measurableSet_Ioc,smul_eq_mul]
  dsimp [A]; ring

theorem stableDensity_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (y : ℝ) : 0 ≤ stableDensity μ y := by
  have hmono : Monotone (absoluteSlope μ) := by
    intro a b h
    rcases h.eq_or_lt with rfl|h
    · rfl
    · have e := absoluteSlope_interval hμ ha (neg_lt_neg h)
      rw [neg_neg,neg_neg] at e
      exact sub_nonneg.mp (e.ge.trans' (mul_nonneg (by positivity [absoluteFourierConstant_pos]) measureReal_nonneg))
  have h := hmono.deriv_nonneg (x := -y)
  rw [(absoluteSlope_derivative hμ ha (-y)).deriv] at h
  exact mul_nonneg (inv_nonneg.mpr (by positivity [absoluteFourierConstant_pos])) h

theorem stableDensity_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 0 < α) (y : ℝ) :
    HasDerivAt (stableDensity μ) (-(2*absoluteFourierConstant)⁻¹ * (stableDensityJet μ 1 (-y)).re) y := by
  have h := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-y) (stableDensityJet_derivative hμ ha 0 (-y))).comp y
    (hasDerivAt_neg y)).const_mul ((2*absoluteFourierConstant)⁻¹)
  apply h.congr_deriv
  dsimp; ring

theorem stableDensity_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 0 < α) : Continuous (stableDensity μ) :=
  continuous_iff_continuousAt.mpr fun y => (stableDensity_hasDerivAt hμ ha y).continuousAt

/-- The Fourier density represents the probability measure itself. -/
theorem withDensity_stableDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) :
    μ = volume.withDensity (fun y => ENNReal.ofReal (stableDensity μ y)) := by
  apply Measure.ext_of_Ioc
  intro a b hab
  have hf := stableDensity_continuous hμ (zero_lt_one.trans ha)
  let A := 2*absoluteFourierConstant
  have hA : A ≠ 0 := (by dsimp [A]; positivity [absoluteFourierConstant_pos] : 0 < A).ne'
  have hD (y : ℝ) : HasDerivAt (fun v => -A⁻¹*absoluteSlope μ (-v)) (stableDensity μ y) y := by
    apply (((absoluteSlope_derivative hμ ha (-y)).comp y (hasDerivAt_neg y)).const_mul (-A⁻¹)).congr_deriv
    change _ = A⁻¹*_
    ring
  have hi : IntervalIntegrable (stableDensity μ) volume a b := hf.intervalIntegrable ..
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD y) hi
  rw [intervalIntegral.integral_of_le hab.le] at he
  have e := absoluteSlope_interval hμ ha hab
  have mass : ∫ y in Ioc a b, stableDensity μ y = μ.real (Ioc a b) := by
    rw [he,show -A⁻¹*absoluteSlope μ (-b) - -A⁻¹*absoluteSlope μ (-a) = A⁻¹*(absoluteSlope μ (-a)-absoluteSlope μ (-b)) by ring,e]
    change A⁻¹*(A*_) = _
    rw [← mul_assoc,inv_mul_cancel₀ hA,one_mul]
  rw [withDensity_apply _ measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi) (ae_of_all _ (stableDensity_nonneg hμ ha)),mass,ofReal_measureReal]

end StablePAM
