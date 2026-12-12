import StablePAM.Comparison.WindowClock
import StablePAM.Noise.StableSemigroup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Pointwise differentiability of the actual clock of the heat-smoothed cube. -/
open MeasureTheory Set Filter Real ENNReal
open scoped Topology ENNReal
namespace StablePAM.SectionFour
open WindowFubini
variable {d : ℕ}

private noncomputable def pref (r : ℝ) := (Real.sqrt (2*Real.pi*r))⁻¹ ^ d

private lemma heat_locally_dominated {a r b : ℝ} (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b)
    (x y : Fin d → ℝ) : heat r x y ≤ ENNReal.ofReal (pref (d := d) a/pref (d := d) b) * heat b x y := by
  have hr := ha.trans_le har
  have hb := hr.trans_le hrb
  have hpos {u : ℝ} (hu : 0 < u) : 0 < pref (d := d) u := by unfold pref; positivity
  rw [heat_eq,heat_eq,← ENNReal.ofReal_mul (div_nonneg (hpos ha).le (hpos hb).le)]
  let E := ∑ i, (x i-y i)^2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change ENNReal.ofReal (pref (d := d) r * exp (-E/(2*r))) ≤ ENNReal.ofReal (_ * (pref (d := d) b * exp (-E/(2*b))))
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,div_mul_cancel₀ _ (hpos hb).ne']
  apply mul_le_mul _ _ (exp_pos _).le (hpos ha).le
  · unfold pref
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))) _
  · apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity : 0 < 2*r) (by positivity : 0 < 2*b)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hrb hE]

private lemma heat_time_continuous {r : ℝ} (hr : 0 < r) (x y : Fin d → ℝ) :
    ContinuousAt (fun u => heat u x y) r := by
  simp only [heat_eq]
  apply ENNReal.continuous_ofReal.continuousAt.comp
  fun_prop (disch := positivity)

attribute [local irreducible] phi boxMeasure heat

private lemma clock_phi_limit (R : ℝ) {t s : ℝ} (hs : s < t) (y : Fin d → ℝ) :
    ContinuousAt (fun u => phi (boxMeasure d R) t u y) s := by
  let a := (t-s)/2
  let b := 2*(t-s)
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  let C := ENNReal.ofReal (pref (d := d) a/pref (d := d) b)
  let W := boxMeasure d R
  have hℓ : ∀ᶠ u : ℝ in 𝓝 s, a ≤ t-u ∧ t-u ≤ b := by
    filter_upwards [Ioo_mem_nhds (show t-b < s by dsimp [b]; linarith) (show s < t-a by dsimp [a]; linarith)] with u hu
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hB : (∫⁻ x, C * heat b x y ∂W) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h := phi_box_le_one (d := d) R (show (0:ℝ)<b from hb) y
    unfold phi at h
    rw [sub_zero] at h
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  unfold phi
  exact tendsto_lintegral_filter_of_dominated_convergence (fun x => C * heat b x y)
    (Eventually.of_forall fun u => measurable_heat.comp (by fun_prop : Measurable fun x : Fin d → ℝ => (t-u,x,y)))
    (hℓ.mono fun u hu => ae_of_all _ fun x => heat_locally_dominated ha hu.1 hu.2 x y) hB
    (ae_of_all _ fun x => (heat_time_continuous (sub_pos.mpr hs) x y).tendsto.comp (continuous_const.sub continuous_id).continuousAt.tendsto)

theorem windowClockDensity_continuousAt {α R t s : ℝ} (hα : 1 ≤ α) (hs : s ∈ Ioo 0 t) :
    ContinuousAt (windowClockDensity d α R t) s := by
  let a := (t-s)/2
  let b := 2*(t-s)
  have ha : 0 < a := by dsimp [a]; linarith [hs.2]
  have hb : 0 < b := by dsimp [b]; linarith [hs.2]
  let C := ENNReal.ofReal (pref (d := d) a/pref (d := d) b)
  let W := boxMeasure d R
  have hℓ : ∀ᶠ u : ℝ in 𝓝 s, a ≤ t-u ∧ t-u ≤ b := by
    filter_upwards [Ioo_mem_nhds (show t-b < s by dsimp [b]; linarith [hs.2]) (show s < t-a by dsimp [a]; linarith [hs.2])] with u hu
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have H {u : ℝ} (hu1 : a ≤ t-u) (hu2 : t-u ≤ b) (y : Fin d → ℝ) :
      phi W t u y ^ α ≤ C*phi W b 0 y := by
    have h := (phi_box_le_one R (show u<t by linarith) y)
    apply (ENNReal.rpow_le_self_of_le_one h hα).trans
    unfold phi
    rw [sub_zero,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun x => heat_locally_dominated ha hu1 hu2 x y)
  have hB : (∫⁻ y, C * phi W b 0 y) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h := heatWindow_mass (d := d) R (show (0:ℝ) ≤ b from hb.le)
    rw [heatWindow,ite_eq_right hb.ne,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.trans_ne (measure_ne_top _ _))
  have hlimc := tendsto_lintegral_filter_of_dominated_convergence (fun y => C*phi W b 0 y)
    (Eventually.of_forall fun u : ℝ => (((phi_meas W t).comp
      (measurable_const.prodMk measurable_id : Measurable fun y : Fin d → ℝ => (u,y))).pow_const α))
    (hℓ.mono fun u hu => ae_of_all _ fun y => H hu.1 hu.2 y) hB
    (ae_of_all _ fun y => (clock_phi_limit R hs.2 y).tendsto.ennrpow_const α)
  have hfin : (∫⁻ y, phi W t s y ^ α) ≠ ∞ := ne_top_of_le_ne_top hB (lintegral_mono
    (fun y => H (by dsimp [a]; linarith [hs.2]) (by dsimp [b]; linarith [hs.2]) y))
  have hlim := ((ENNReal.tendsto_toReal hfin).comp hlimc).div_const (R^d)
  change Tendsto _ _ _
  simpa only [windowClockDensity,ite_eq_left hs] using hlim.congr' (by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    simp [windowClockDensity, W,hu])


theorem windowClockDensity_measurable (α R t : ℝ) :
    Measurable (windowClockDensity d α R t) :=
  Measurable.ite measurableSet_Ioo
    (((phi_meas (boxMeasure d R) t).pow_const α).lintegral_prod_right'.ennreal_toReal.div_const _) measurable_const

theorem windowClockScale_pos (hd : 1 ≤ d) {α c R t s : ℝ} (hα : 1 ≤ α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (hs : 0 ≤ s) (hst : s < t) :
    0 < windowClockScale d α c R t s :=
  lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (sub_pos.mpr hst) _))
    (windowClockScale_bounds hd hα hc hR hs hst.le).1

private lemma clockIntegral_derivative (hd : 1 ≤ d) {α R t s : ℝ} (hα : 1 ≤ α)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun u => ∫ r in Ioo u t, windowClockDensity d α R t r) (-windowClockDensity d α R t s) s := by
  let g := windowClockDensity d α R t
  have hm : Measurable g := windowClockDensity_measurable ..
  have hi : IntegrableOn g (Ioo s t) := by
    apply (integrableOn_const (C := (2:ℝ)^d) (by simp)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := s) (b := t))] with r hr
    obtain ⟨hlo,hhi⟩ := windowClockDensity_large hd hα hR (show r ∈ Ioo 0 t from ⟨hs.1.trans hr.1,hr.2⟩)
    exact (Real.norm_of_nonneg ((by positivity : 0 ≤ (2:ℝ)^(d-1)).trans hlo)).le.trans hhi
  have hii : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le]
    exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hi
  apply (intervalIntegral.integral_hasDerivAt_left hii hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (windowClockDensity_continuousAt hα hs)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hs.2] with u hu
  exact (intervalIntegral.integral_of_le hu.le).trans integral_Ioc_eq_integral_Ioo |>.symm

/-- The scale of the actual heat-window clock solves the scalar backward clock ODE. -/
theorem windowClockScale_hasDerivAt (hd : 1 ≤ d) {α c R t s : ℝ} (hα : 1 ≤ α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (windowClockScale d α c R t)
      (-(c/α) * windowClockDensity d α R t s * (windowClockScale d α c R t s)^(1-α)) s := by
  let V := c * ∫ r in Ioo s t, windowClockDensity d α R t r
  have hr : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have ha : 0 < α := zero_lt_one.trans_le hα
  have hV : 0 < V := by
    have hnn : 0 ≤ V := mul_nonneg hc.le (integral_nonneg (fun r => by unfold windowClockDensity; split_ifs <;> positivity))
    apply hnn.lt_of_ne'
    intro h
    have hp := windowClockScale_pos hd hα hc hR hs.1.le hs.2
    change 0 < V^(1/α) at hp
    rw [h,Real.zero_rpow (one_div_pos.mpr ha).ne'] at hp
    exact hp.false
  have h := ((clockIntegral_derivative hd hα hR hs).const_mul c).rpow_const (p := 1/α) (Or.inl hV.ne')
  convert h using 1
  · rfl
  change -(c/α) * _ * (V^(1/α))^(1-α) = c * (-_) * (1/α) * V^(1/α-1)
  rw [← Real.rpow_mul hV.le,show (1/α)*(1-α)=1/α-1 by field_simp]
  ring

/-- Time derivative of a Lipschitz test smoothed by the actual stable window increment. -/
theorem stableSmooth_windowClock_hasDerivAt (hd : 1 ≤ d) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (x : ℝ) :
    HasDerivAt (fun u => stableSmooth μ f (windowClockScale d α c R t u) x)
      ((∫ y, deriv f (x + windowClockScale d α c R t s * y) * y ∂μ) *
       (-(c/α) * windowClockDensity d α R t s * (windowClockScale d α c R t s)^(1-α))) s :=
  (stableSmooth_scale_derivative hμ ha hf (windowClockScale_pos hd ha.le hc hR hs.1.le hs.2) x).comp s
    (windowClockScale_hasDerivAt hd ha.le hc hR hs)


/-- Monotonicity along the entire closed time interval, including the terminal value. -/
theorem windowClockScale_antitoneOn (hd : 1 ≤ d) {α c R t : ℝ} (ha : 1 ≤ α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) : AntitoneOn (windowClockScale d α c R t) (Icc 0 t) := by
  intro s hs u hu hsu
  let g := windowClockDensity d α R t
  have hr : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have hn (r : ℝ) : 0 ≤ g r := by dsimp [g,windowClockDensity]; split_ifs <;> positivity
  have hi : IntegrableOn g (Ioo s t) := by
    apply (integrableOn_const (C := (2:ℝ)^d) (by simp)).mono' (windowClockDensity_measurable ..).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := s) (b := t))] with r hr
    exact (Real.norm_of_nonneg (hn r)).le.trans (windowClockDensity_large hd ha hR ⟨hs.1.trans_lt hr.1,hr.2⟩).2
  apply Real.rpow_le_rpow (mul_nonneg hc.le (integral_nonneg hn)) _ (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le)
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ (Ioo_subset_Ioo_left hsu))

/-- Integrated spatially uniform time-derivative bound for every Lipschitz test, in the
form of a nonnegative Lebesgue integral. This controls the supremum without a measurability assumption. -/
theorem stableSmooth_windowClock_time_variation (hd : 1 ≤ d) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c R t : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (ht : 0 < t) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    (∫⁻ s in Ioo 0 t, ⨆ x : ℝ, ENNReal.ofReal |deriv (fun u => stableSmooth μ f (windowClockScale d α c R t u) x) s|) ≤
    ENNReal.ofReal (∫ y, |y| ∂μ) * ENNReal.ofReal (windowClockScale d α c R t 0) := by
  let S := Ioo (0:ℝ) t
  let σ := windowClockScale d α c R t
  let M := ∫ y, |y| ∂μ
  have hM : 0 ≤ M := integral_nonneg abs_nonneg
  have D (s : ℝ) (hs : s ∈ S) := windowClockScale_hasDerivAt hd ha.le hc hR hs
  have anti := windowClockScale_antitoneOn hd ha.le hc hR
  have anti' : AntitoneOn σ S := anti.mono Ioo_subset_Icc_self
  have hder (s : ℝ) (hs : s ∈ S) : HasDerivWithinAt σ (deriv σ s) S s :=
    (D s hs).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hneg (s : ℝ) (hs : s ∈ S) : deriv σ s ≤ 0 := by
    rw [(D s hs).deriv]
    have hnn := (windowClockDensity_large hd ha.le hR hs).1
    have hsg : 0 ≤ windowClockDensity d α R t s := (by positivity : 0 ≤ (2:ℝ)^(d-1)).trans hnn
    have hp := (windowClockScale_pos hd ha.le hc hR hs.1.le hs.2).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc.le (zero_lt_one.trans ha).le)) hsg) (Real.rpow_nonneg hp _)
  have him : σ '' S ⊆ Icc 0 (σ 0) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨(windowClockScale_pos hd ha.le hc hR hs.1.le hs.2).le,anti ⟨le_rfl, ht.le⟩ ⟨hs.1.le,hs.2.le⟩ hs.1.le⟩
  calc
    _ ≤ ∫⁻ s in S, ENNReal.ofReal M * ENNReal.ofReal (-deriv σ s) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      apply iSup_le
      intro x
      rw [← ENNReal.ofReal_mul hM]
      apply ENNReal.ofReal_le_ofReal
      have hσ := windowClockScale_pos hd ha.le hc hR hs.1.le hs.2
      have hv := (stableSmooth_scale_derivative hμ ha hf hσ x).differentiableAt.hasDerivAt.comp s (D s hs).differentiableAt.hasDerivAt
      change |deriv ((fun r => stableSmooth μ f r x) ∘ σ) s| ≤ _
      rw [hv.deriv,abs_mul,abs_of_nonpos (hneg s hs)]
      exact mul_le_mul_of_nonneg_right (stableSmooth_scale_derivative_bound hμ ha hf hσ x) (neg_nonneg.mpr (hneg s hs))
    _ = ENNReal.ofReal M * volume (σ '' S) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_deriv_eq_volume_image_of_antitoneOn measurableSet_Ioo hder anti']
    _ ≤ _ := by
      have he : volume (σ '' S) ≤ ENNReal.ofReal (σ 0) := by
        simpa only [Real.volume_Icc,sub_zero] using (measure_mono (μ := (volume : Measure ℝ)) him)
      gcongr

end StablePAM.SectionFour
