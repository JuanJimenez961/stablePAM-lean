import StablePAM.Windows.HeatLayer
import StablePAM.Comparison.SmoothedAbsoluteGenerator

/-! The clock of the heat-smoothed box in the stable comparison. -/
open MeasureTheory Set ENNReal
open scoped NNReal
namespace StablePAM.SectionFour
open WindowFubini

/-- The clock density, written as the normalized spatial integral of Φᵅ. -/
noncomputable def windowClockDensity (d : ℕ) (α R t s : ℝ) : ℝ :=
  if s ∈ Ioo 0 t then (∫⁻ y, phi (boxMeasure d R) t s y ^ α).toReal / R^d else 0

/-- The scale of the increment of the stable window process from s to t. -/
noncomputable def windowClockScale (d : ℕ) (α c R t s : ℝ) : ℝ :=
  (c * ∫ r in Ioo s t, windowClockDensity d α R t r) ^ (1/α)

private theorem clockDensity_measurable (d : ℕ) (α R t : ℝ) :
    Measurable (windowClockDensity d α R t) :=
  Measurable.ite measurableSet_Ioo
    (((phi_meas (boxMeasure d R) t).pow_const α).lintegral_prod_right'.ennreal_toReal.div_const _) measurable_const

private theorem clockDensity_nonneg (d : ℕ) (α t s : ℝ) {R : ℝ} (hR : 0 < R) :
    0 ≤ windowClockDensity d α R t s := by
  unfold windowClockDensity
  split_ifs <;> positivity

private theorem clock_box_mass (d : ℕ) {R : ℝ} (hR : 0 < R) :
    boxMeasure d R univ = ENNReal.ofReal ((2*R)^d) := by
  simp only [boxMeasure, Measure.restrict_apply_univ, Real.volume_Icc_pi,
    show R - -R = 2*R by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (show 0 ≤ 2*R by positivity)]

attribute [local irreducible] phi boxMeasure heat
set_option maxHeartbeats 600000 in
private theorem density_bound_of_layer {d : ℕ} {α R t s B : ℝ} (hα : 1 ≤ α)
    (hR : 0 < R) (hs : s ∈ Ioo 0 t) (hB : 0 ≤ B) (hLayer :
      (∫⁻ y : Fin d → ℝ, ENNReal.ofReal |(phi (boxMeasure d R) t s y).toReal -
        (Icc (fun _ => -R) (fun _ => R)).indicator (fun _ => (1:ℝ)) y|) ≤ ENNReal.ofReal B) :
    (2*R)^d - α*B ≤ windowClockDensity d α R t s * R^d ∧ windowClockDensity d α R t s ≤ (2:ℝ)^d := by
  let Q := Icc (fun _ : Fin d => -R) (fun _ => R)
  let u := phi (boxMeasure d R) t s
  let χ := Q.indicator (fun _ => (1:ℝ))
  let D := fun y => |(u y).toReal - χ y|
  have hu : Measurable u := (phi_meas (boxMeasure d R) t).comp (measurable_const.prodMk measurable_id :
    Measurable (fun y : Fin d → ℝ => (s,y)))
  have hχ : Measurable χ := measurable_const.indicator measurableSet_Icc
  have hD : Measurable D := continuous_abs.measurable.comp (hu.ennreal_toReal.sub hχ)
  have hDint : Integrable D := by
    refine ⟨hD.aestronglyMeasurable,?_⟩
    change (∫⁻ y, ‖D y‖ₑ) < ∞
    simpa only [D,Real.eNorm_eq_ofReal_abs,abs_abs] using hLayer.trans_lt ENNReal.ofReal_lt_top
  have hDb : ∫ y, D y ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ fun y => abs_nonneg _)]
    exact hLayer
  have h₁ (y) : u y ≤ 1 := phi_box_le_one R hs.2 y
  have hp (y) : u y ^ α ≤ u y := by simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge (h₁ y) hα
  have hmass : (∫⁻ y, u y) = ENNReal.ofReal ((2*R)^d) := by
    have h := heatWindow_mass (d := d) R hs.2.le
    rw [heatWindow,ite_eq_right hs.2.ne,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h.trans (clock_box_mass d hR)
  have hpow := (lintegral_mono hp).trans_eq hmass
  have hi := integrable_toReal_of_lintegral_ne_top (hu.pow_const α).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpow)
  have hpi : (∫ y, (u y ^ α).toReal) = (∫⁻ y, u y ^ α).toReal :=
    integral_toReal (hu.pow_const α).aemeasurable (ae_of_all _ fun y =>
      (hp y).trans_lt ((h₁ y).trans_lt ENNReal.one_lt_top))
  have hχint : Integrable χ :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hχmass : (∫ y, χ y) = (2*R)^d := by
    change (∫ y, Q.indicator _ y) = _
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
    rw [measureReal_def]
    have hv := congrArg ENNReal.toReal (clock_box_mass d hR)
    simpa only [boxMeasure,Measure.restrict_apply_univ,ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*R)^d)] using hv
  have hepoint (y) : χ y ≤ (u y ^ α).toReal + α*D y := by
    have hnn := ENNReal.toReal_nonneg (a := u y)
    have hle : (u y).toReal ≤ 1 := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (h₁ y)
    rw [← ENNReal.toReal_rpow]
    by_cases hy : y ∈ Q
    · have hh := one_add_mul_self_le_rpow_one_add (s := (u y).toReal-1) (by linarith) hα
      rw [show 1+((u y).toReal-1) = (u y).toReal by ring] at hh
      simp only [D,χ,indicator_of_mem hy,abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · simp only [χ,indicator_of_notMem hy]
      exact add_nonneg (Real.rpow_nonneg hnn _) (mul_nonneg (by linarith) (abs_nonneg _))
  have hl := integral_mono hχint (hi.add (hDint.const_mul α)) hepoint
  simp only [Pi.add_apply] at hl
  rw [hχmass,integral_add hi (hDint.const_mul α),integral_const_mul,hpi] at hl
  rw [windowClockDensity,ite_eq_left hs,div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hDb (by linarith : 0 ≤ α)]
  · apply (div_le_iff₀ (pow_pos hR d)).mpr
    rw [← mul_pow]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*R)^d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow


noncomputable def windowClockError (d : ℕ) (α : ℝ) : ℝ :=
  α * ((2:ℝ)^d * d * Real.sqrt (2/Real.pi))

/-- Radius beyond which the density of the clock is uniformly bounded below. -/
noncomputable def windowClockRadius (d : ℕ) (α t : ℝ) : ℝ :=
  max 1 (windowClockError d α * Real.sqrt t / (2:ℝ)^(d-1))

/-- The equivalent definition of g as the integral of the αth power of κ. -/
theorem windowClockDensity_eq_kappa {d : ℕ} {α R t s : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hs : s ∈ Ioo 0 t) :
    windowClockDensity d α R t s =
      (∫⁻ y, (ENNReal.ofReal (R^(-(d:ℝ)/α)) * phi (boxMeasure d R) t s y)^α).toReal := by
  have e : (ENNReal.ofReal (R^(-(d:ℝ)/α)))^α = ENNReal.ofReal ((R^d)⁻¹) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) hα.le,← Real.rpow_mul hR.le,
      div_mul_cancel₀ _ hα.ne',Real.rpow_neg hR.le,Real.rpow_natCast]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le,e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),windowClockDensity,ite_eq_left hs]
  ring

/-- The density g differs from 2^d by at most C(d,α)√(t−s)/R. -/
theorem windowClockDensity_bounds {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ}
    (hα : 1 ≤ α) (hR : 0 < R) (hs : s ∈ Ioo 0 t) :
    (2:ℝ)^d - windowClockError d α * Real.sqrt (t-s) / R ≤ windowClockDensity d α R t s ∧
      windowClockDensity d α R t s ≤ (2:ℝ)^d := by
  have H := density_bound_of_layer hα hR hs (by positivity) (heat_layer (d := d) R hR hs.2)
  refine ⟨?_,H.2⟩
  apply (le_of_mul_le_mul_right ?_ (pow_pos hR d))
  calc
    ((2:ℝ)^d - windowClockError d α * Real.sqrt (t-s) / R) * R^d =
      (2*R)^d - α*((2:ℝ)^d*d*Real.sqrt (2/Real.pi)*R^(d-1)*Real.sqrt (t-s)) := by
        have he : R^d / R = R^(d-1) := by
          obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          rw [pow_succ]; simp [hR.ne']
        rw [sub_mul,mul_pow,show windowClockError d α * Real.sqrt (t-s) / R * R^d =
          windowClockError d α * Real.sqrt (t-s) * (R^d/R) by ring,he]
        unfold windowClockError
        ring
    _ ≤ _ := H.1

/-- The clock density is between 2^(d−1) and 2^d throughout the open time interval. -/
theorem windowClockDensity_large {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ} (hα : 1 ≤ α)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) :
    (2:ℝ)^(d-1) ≤ windowClockDensity d α R t s ∧ windowClockDensity d α R t s ≤ (2:ℝ)^d := by
  have hr := (le_max_left 1 _).trans hR
  obtain ⟨lo,hi⟩ := windowClockDensity_bounds hd hα (zero_lt_one.trans_le hr) hs
  have hc : 0 ≤ windowClockError d α := by unfold windowClockError; positivity [zero_lt_one.trans_le hα]
  have hpow : (2:ℝ)^d = 2^(d-1)*2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp [pow_succ]
  have hb := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(d-1))).mp ((le_max_right _ _).trans hR)
  have hl : windowClockError d α * Real.sqrt (t-s) / R ≤ (2:ℝ)^(d-1) := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
    rw [mul_comm _ R]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hs.1] : t-s ≤ t)) hc).trans hb
  exact ⟨by linarith [hpow],hi⟩

private theorem windowClock_integral {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ}
    (hα : 1 ≤ α) (hR : windowClockRadius d α t ≤ R) (hs : 0 ≤ s) (ht : s ≤ t) :
    (2:ℝ)^(d-1)*(t-s) ≤ ∫ r in Ioo s t, windowClockDensity d α R t r ∧
    (∫ r in Ioo s t, windowClockDensity d α R t r) ≤ (2:ℝ)^d*(t-s) := by
  let S := Ioo s t
  have hr : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have hb (r) (h : r ∈ S) := windowClockDensity_large hd hα hR (show r ∈ Ioo 0 t from ⟨hs.trans_lt h.1,h.2⟩)
  have hm := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := s) (b := t))
  have hi : IntegrableOn (windowClockDensity d α R t) S := by
    apply (integrableOn_const (C := (2:ℝ)^d) (by simp [S])).mono' (clockDensity_measurable _ _ _ _).aestronglyMeasurable
    exact hm.mono fun r h => (Real.norm_of_nonneg (clockDensity_nonneg d α t r hr)).le.trans (hb r h).2
  have lo := integral_mono_ae (integrableOn_const (C := (2:ℝ)^(d-1)) (s := S) (by simp [S])) hi
    (hm.mono fun r h => (hb r h).1)
  have up := integral_mono_ae hi (integrableOn_const (C := (2:ℝ)^d) (s := S) (by simp [S]))
    (hm.mono fun r h => (hb r h).2)
  simpa only [S,setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr ht),smul_eq_mul,
    mul_comm (t-s)] using And.intro lo up

/-- Equation (4.3) for the stable scale at every time between zero and t. -/
theorem windowClockScale_bounds {d : ℕ} (hd : 1 ≤ d) {α c R t s : ℝ} (hα : 1 ≤ α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (hs : 0 ≤ s) (ht : s ≤ t) :
    (c*(2:ℝ)^(d-1))^(1/α) * (t-s)^(1/α) ≤ windowClockScale d α c R t s ∧
    windowClockScale d α c R t s ≤ (c*(2:ℝ)^d)^(1/α) * (t-s)^(1/α) := by
  obtain ⟨h1,h2⟩ := windowClock_integral hd hα hR hs ht
  have e : 0 ≤ 1/α := by positivity [zero_lt_one.trans_le hα]
  unfold windowClockScale
  rw [← Real.mul_rpow (by positivity : 0 ≤ c*(2:ℝ)^(d-1)) (sub_nonneg.mpr ht),
    ← Real.mul_rpow (by positivity : 0 ≤ c*(2:ℝ)^d) (sub_nonneg.mpr ht),mul_assoc,mul_assoc]
  exact ⟨Real.rpow_le_rpow (mul_nonneg hc.le (mul_nonneg (by positivity) (sub_nonneg.mpr ht)))
      (mul_le_mul_of_nonneg_left h1 hc.le) e,
    Real.rpow_le_rpow (mul_nonneg hc.le ((mul_nonneg (by positivity) (sub_nonneg.mpr ht)).trans h1))
      (mul_le_mul_of_nonneg_left h2 hc.le) e⟩

/-- Clock bounds on the time slab used in (4.23). -/
theorem windowClockScale_slab {d : ℕ} (hd : 1 ≤ d) {α c R t s : ℝ} (hα : 1 ≤ α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (ht : 0 < t) (hs : s ∈ Icc (t/2) (3*t/4)) :
    (c*(2:ℝ)^(d-1)*t/4)^(1/α) ≤ windowClockScale d α c R t s ∧
      windowClockScale d α c R t s ≤ (c*(2:ℝ)^d*t/2)^(1/α) := by
  obtain ⟨h1,h2⟩ := windowClock_integral hd hα hR (by linarith [hs.1] : 0 ≤ s) (by linarith [hs.2] : s ≤ t)
  have e : 0 ≤ 1/α := by positivity [zero_lt_one.trans_le hα]
  have lo : (2:ℝ)^(d-1)*(t/4) ≤ (2:ℝ)^(d-1)*(t-s) := by gcongr; linarith [hs.2]
  have hi : (2:ℝ)^d*(t-s) ≤ (2:ℝ)^d*(t/2) := by gcongr; linarith [hs.1]
  have l := mul_le_mul_of_nonneg_left (lo.trans h1) hc.le
  have u := mul_le_mul_of_nonneg_left (h2.trans hi) hc.le
  unfold windowClockScale
  constructor
  · apply Real.rpow_le_rpow (by positivity) _ e
    linarith only [l]
  · apply Real.rpow_le_rpow ((by positivity : 0 ≤ c*((2:ℝ)^(d-1)*(t/4))).trans l) _ e
    linarith only [u]

/-- Equation (4.23) for the actual heat-window clock and the smoothed absolute value. -/
theorem windowClock_generator_uniform_positive {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {C : ℝ≥0}
    (hμ : μ ≤ (C:ℝ≥0∞) • volume) (hfirst : Integrable (fun y : ℝ => y) μ)
    {α K t c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hK : 0 < K) (ht : 0 < t) (hc : 0 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ R ≥ windowClockRadius d α t, ∀ s ∈ Icc (t/2) (3*t/4), ∀ x,
      |x| ≤ K → k ≤ oneSidedGenerator α (smoothedAbs μ (windowClockScale d α c R t s)) x := by
  let lo := (c*(2:ℝ)^(d-1)*t/4)^(1/α)
  let hi := (c*(2:ℝ)^d*t/2)^(1/α)
  obtain ⟨A,B,_,_,_,hk,hG⟩ := smoothedAbs_generator_uniform_positive μ hμ hfirst
    (fun R s => windowClockScale d α c R t s) (σLo := lo) (σHi := hi) hα hα2 hK ht.le
    (by dsimp only [lo]; positivity) (fun _ hR _ hs => windowClockScale_slab hd hα.le hc hR ht hs)
  refine ⟨absoluteGeneratorLowerConstant μ α K hi A B,hk,?_⟩
  intro R hR s hs x hx
  let S := (fun sx : ℝ × ℝ => oneSidedGenerator α (smoothedAbs μ (windowClockScale d α c R t sx.1)) sx.2) ''
    (Icc (t/2) (3*t/4) ×ˢ Icc (-K) K)
  have hmem : oneSidedGenerator α (smoothedAbs μ (windowClockScale d α c R t s)) x ∈ S :=
    ⟨(s,x),⟨hs,abs_le.mp hx⟩,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨⟨r,y⟩,hr,rfl⟩
    obtain ⟨hscale,_⟩ := windowClockScale_slab hd hα.le hc hR ht hr.1
    have hlo : 0 < windowClockScale d α c R t r := (by dsimp only [lo]; positivity : 0 < lo).trans_le hscale
    let : NullSingletonClass μ := ⟨fun z => le_antisymm ((hμ {z}).trans (by simp)) bot_le⟩
    change 0 ≤ oneSidedGenerator α (smoothedAbs μ (windowClockScale d α c R t r)) y
    rw [oneSidedGenerator_smoothedAbs hfirst hα hlo y (integrable_absoluteGeneratorWeight hμ hα hα2 hlo y)]
    refine mul_nonneg (by positivity [sub_pos.mpr hα]) (integral_nonneg fun z => ?_)
    unfold absoluteGeneratorWeight
    split_ifs with h <;> first | exact Real.rpow_nonneg (by linarith) _ | exact le_rfl
  exact (hG R hR).trans (csInf_le hb hmem)

end StablePAM.SectionFour
