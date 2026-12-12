import StablePAM.Noise.StableNoiseIndependence
import StablePAM.Windows.ManuscriptNormalization
import StablePAM.LargeMarks.LargeFirstHeat

/-! Spatial averages of the additive heat convolution on the given stable noise. -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace StablePAM.SectionFour.Additive
open WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t : ℝ}

/-- The deterministic kernel of the additive mild solution at a fixed time and point. -/
noncomputable def pointHeat (t : ℝ) (x : Fin d → ℝ) (q : SpaceTime d) : ℝ :=
  if q.1 ∈ Ioo 0 t then (heat (t-q.1) x q.2).toReal else 0

lemma measurable_pointHeat (t : ℝ) :
    Measurable (uncurry (pointHeat (d := d) t)) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) measurableSet_Ioo)
    ((measurable_heat.comp (show Measurable (fun z : (Fin d → ℝ) × SpaceTime d =>
      (t-z.2.1,z.1,z.2.2)) by fun_prop)).ennreal_toReal) measurable_const

private lemma point_meas (t : ℝ) (x : Fin d → ℝ) : Measurable (pointHeat t x) :=
  (measurable_pointHeat t).comp (measurable_const.prodMk measurable_id)

private lemma point_nn (t : ℝ) (x : Fin d → ℝ) (q : SpaceTime d) : 0 ≤ pointHeat t x q := by
  unfold pointHeat
  split <;> positivity

lemma integrable_pointHeat_pow {p : ℝ} (hp : 0 < p) (hγ : 0 < heatChaosGamma d p)
    (ht : 0 ≤ t) (x : Fin d → ℝ) : Integrable (fun q => pointHeat t x q ^ p) := by
  have hm := (point_meas t x).pow_const p
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖pointHeat t x q ^ p‖ₑ ∂((volume : Measure ℝ).prod volume)) < ∞
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  have h (s : ℝ) : (∫⁻ y, ‖pointHeat t x (s,y) ^ p‖ₑ) =
      (Ioo 0 t).indicator (fun r => ∫⁻ y, heat (t-r) x y ^ p) s := by
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]
      apply lintegral_congr
      intro y
      simp only [pointHeat, ite_eq_left hs, Real.eNorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal (show heat (t-s) x y ≠ ∞ from ENNReal.ofReal_ne_top)]
    · simp [pointHeat, hs, Real.zero_rpow hp.ne']
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_heat_pow_flat hp hγ ht]
  exact ENNReal.ofReal_lt_top

private lemma shifted_meas (N : Kernel Ω (Atom (Fin d → ℝ))) [IsSFiniteKernel N] :
    Measurable fun z : (Fin d → ℝ) × Ω => (N z.2).map (shiftEquiv (-z.1)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let K : Kernel ((Fin d → ℝ) × Ω) (Atom (Fin d → ℝ)) := N.comap (Prod.snd : (Fin d → ℝ) × Ω → Ω) measurable_snd
  have hm : Measurable (fun v : ((Fin d → ℝ) × Ω) × Atom (Fin d → ℝ) =>
      shiftEquiv (-v.1.1) v.2) := by simp only [shiftEquiv_apply]; fun_prop
  have H := (measurable_const.indicator (hm hS) :
    Measurable (((fun v : ((Fin d → ℝ) × Ω) × Atom (Fin d → ℝ) =>
      shiftEquiv (-v.1.1) v.2) ⁻¹' S).indicator fun _ => (1:ℝ≥0∞))).lintegral_kernel_prod_right' (κ := K)
  convert H using 1
  funext z
  rw [Measure.map_apply (shiftEquiv (-z.1)).measurable hS]
  symm
  change (∫⁻ p, ((shiftEquiv (-z.1)) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) p ∂(N z.2)) = _
  rw [lintegral_indicator_const ((shiftEquiv (-z.1)).measurable hS), one_mul]

private lemma shift_cut (α t a : ℝ) (x : Fin d → ℝ) (m : Measure (Atom (Fin d → ℝ))) :
    detMarkIntegral α (pointHeat t 0) (Ioi a) (m.map (shiftEquiv (-x))) =
    detMarkIntegral α (pointHeat t x) (Ioi a) m := by
  let e := shiftEquiv (-x)
  have h (p : Atom (Fin d → ℝ)) : markAmplitude (pointHeat t 0) (Ioi a) (e p) =
      markAmplitude (pointHeat t x) (Ioi a) p := by
    simp [e, markAmplitude, pointHeat, shiftEquiv_apply, heat_add_right]
  have hc := integral_map_equiv (μ := intensity d α) e (markAmplitude (pointHeat t 0) (Ioi a))
  rw [show (intensity d α).map e = _ from intensity_map_shift α (-x)] at hc
  simp only [h] at hc
  unfold detMarkIntegral compInt
  rw [integral_map_equiv, hc]
  simp only [h, e] at *

private lemma cut_meas (α t : ℝ) {a : ℝ} (ha : 0 < a) :
    Measurable (detMarkIntegral α (pointHeat (d := d) t 0) (Ioi a)) :=
  (measurable_integral_nonnegative (measurable_markAmplitude (point_meas t 0) measurableSet_Ioi)
    (markAmplitude_nonneg (point_nn t 0) (Ioi_subset_Ioi ha.le))).sub measurable_const


omit [IsSFiniteKernel N] in
private lemma shift_law (hN : SatisfiesMecke N P (intensity d α)) (x : Fin d → ℝ)
    {F : Measure (Atom (Fin d → ℝ)) → ℝ} (hF : Measurable F) :
    IdentDistrib (fun ω => F ((N ω).map (shiftEquiv (-x)))) (fun ω => F (N ω)) P P := by
  let K := N.map (shiftEquiv (-x))
  have hK : SatisfiesMecke K P (intensity d α) := by
    simpa only [intensity_map_shift] using satisfiesMecke_map hN (shiftEquiv (-x))
  have h : IdentDistrib (fun ω => F (K ω)) (fun ω => F (N ω)) P P :=
    ⟨(hF.comp K.measurable).aemeasurable, (hF.comp N.measurable).aemeasurable,
      map_comp_eq_of_satisfiesMecke hK hN hF⟩
  simpa only [K, Kernel.map_apply _ (shiftEquiv (-x)).measurable] using h

private lemma origin_version (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hdα : (d:ℝ)*(α-1)/2 < 1) (ht : 0 ≤ t) :
    ∃ F : Measure (Atom (Fin d → ℝ)) → ℝ, Measurable F ∧
      IsDetStableIntegral N P α (pointHeat t 0) (fun ω => F (N ω)) := by
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec ha2 hdα
  have hi : Integrable (pointHeat (d := d) t 0) := by
    simpa using integrable_pointHeat_pow (d := d) (p := 1) zero_lt_one (by simp [heatChaosGamma]) ht 0
  obtain ⟨X,hm,hiX,hL,_⟩ := exists_detMarkIntegral_L1 hN ha hp hp2 (point_meas t 0)
    (point_nn t 0) hi (integrable_pointHeat_pow (zero_lt_one.trans (ha.trans hp))
      (by simpa [heatChaosGamma] using sub_pos.mpr hpd) ht 0)
  have hX : IsDetStableIntegral N P α (pointHeat t 0) X := ⟨hm,hiX,hL⟩
  obtain ⟨F,hF,hFX⟩ := hX.exists_restrict_version (point_meas t 0) (point_nn t 0) univ (by simp)
  simp only [Measure.restrict_univ] at hFX
  refine ⟨F,hF,hF.comp N.measurable,hiX.congr hFX.symm,?_⟩
  apply hL.congr'
  exact .of_forall fun a => eLpNorm_congr_ae (hFX.mono fun ω h => by simp [h])

private lemma spatial_integrable (W : Measure (Fin d → ℝ)) [IsFiniteMeasure W]
    (hN : SatisfiesMecke N P (intensity d α)) {F : Measure (Atom (Fin d → ℝ)) → ℝ}
    (hm : Measurable F) (hi : Integrable (fun ω => F (N ω)) P) :
    Integrable (fun z : (Fin d → ℝ) × Ω => F ((N z.2).map (shiftEquiv (-z.1)))) (W.prod P) := by
  apply (integrable_prod_iff (hm.comp (shifted_meas N)).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => (shift_law hN x hm).integrable_iff.mpr hi, ?_⟩
  apply (integrable_const (∫ ω, ‖F (N ω)‖ ∂P)).congr
  exact ae_of_all _ fun x => Eq.symm (IdentDistrib.integral_eq (IdentDistrib.norm (shift_law hN x hm)))

omit [IsSFiniteKernel N] in
/-- The same spatial translation of the noise gives a jointly measurable additive field
and transfers the cutoff error at the origin to every spatial point. -/
private lemma shifted_version (hN : SatisfiesMecke N P (intensity d α))
    {F : Measure (Atom (Fin d → ℝ)) → ℝ} (hm : Measurable F)
    (hF : IsDetStableIntegral N P α (pointHeat t 0) (fun ω => F (N ω))) (x : Fin d → ℝ) :
    IsDetStableIntegral N P α (pointHeat t x) (fun ω => F ((N ω).map (shiftEquiv (-x)))) := by
  constructor
  · exact hm.comp ((Measure.measurable_map (shiftEquiv (-x)) (shiftEquiv (-x)).measurable).comp N.measurable)
  · exact (shift_law hN x hm).integrable_iff.mpr hF.integrable
  apply hF.cutoff_l1.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h := ((shift_law hN x (F := fun m => detMarkIntegral α (pointHeat t 0) (Ioi a) m - F m)
    ((cut_meas α t ha).sub hm)).eLpNorm_eq 1).symm
  simpa only [shift_cut] using h


private lemma heat_section (R t : ℝ) (q : SpaceTime d) :
    Integrable (fun x => pointHeat t x q) (boxMeasure d R) ∧
    (∫ x, pointHeat t x q ∂boxMeasure d R) =
      if q.1 ∈ Ioo 0 t then (phi (boxMeasure d R) t q.1 q.2).toReal else 0 := by
  by_cases h : q.1 ∈ Ioo 0 t
  · have mk : Measurable (fun x : Fin d → ℝ => (t-q.1,x,q.2)) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have H := (measurable_heat (d := d)).comp mk
    have hm : Measurable (fun x : Fin d → ℝ => heat (t-q.1) x q.2) := H
    have hfin := ((phi_box_le_one R h.2 q.2).trans_lt ENNReal.one_lt_top).ne
    simp only [pointHeat, ite_eq_left h]
    exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin,
      integral_toReal hm.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)⟩
  · simp [pointHeat,h]

/-- At a positive lower cutoff the spatial integral and the compensated Poisson
integral commute. The identity holds on the given noise, with no upper cutoff. -/
theorem cutoff_fubini (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    {R a : ℝ} (hR : 0 < R) (hcut : 0 < a) :
    ∀ᵐ ω ∂P, R^(-(d:ℝ)/α) * (∫ x, detMarkIntegral α (pointHeat t x) (Ioi a) (N ω)
        ∂boxMeasure d R) = detMarkIntegral α (heatStableAmplitude d α R t) (Ioi a) (N ω) := by
  let W := boxMeasure d R
  let c := R^(-(d:ℝ)/α)
  let G := fun (x : Fin d → ℝ) (z : Atom (Fin d → ℝ)) =>
    c * markAmplitude (pointHeat t x) (Ioi a) z
  let B := markAmplitude (heatStableAmplitude d α R t) (Ioi a)
  have hc : 0 ≤ c := Real.rpow_nonneg hR.le _
  have hm : Measurable (uncurry G) := by
    apply measurable_const.mul
    apply Measurable.mul
    · exact (measurable_pointHeat t).comp (show Measurable (fun v : (Fin d → ℝ) × Atom (Fin d → ℝ) =>
          (v.1,v.2.1,v.2.2.1)) by fun_prop)
    · exact (measurable_id.indicator measurableSet_Ioi).comp (by fun_prop)
  have sec (z : Atom (Fin d → ℝ)) : Integrable (fun x => G x z) W ∧ (∫ x, G x z ∂W) = B z := by
    obtain ⟨hi,he⟩ := heat_section R t (z.1,z.2.1)
    refine ⟨(hi.mul_const _).const_mul _, ?_⟩
    simp only [G,B,markAmplitude,integral_const_mul,integral_mul_const,W,he,heatStableAmplitude,
      comparisonKappa,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),c]
    split_ifs <;> ring
  have hprod (m : Measure (Atom (Fin d → ℝ))) [SFinite m] (hi : Integrable B m) :
      Integrable (uncurry G) (W.prod m) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (sec z).1, hi.congr (ae_of_all _ fun z => ?_)⟩
    rw [← (sec z).2]
    apply integral_congr_ae
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg hc
      (markAmplitude_nonneg (point_nn t x) (Ioi_subset_Ioi hcut.le) z))).symm
  have hiB : Integrable B (intensity d α) := integrable_markAmplitude
    (by simpa only [Real.rpow_one] using (integrable_heatStableAmplitude_rpow
      (d := d) (α := α) (t := t) hR (le_refl (1:ℝ)))) (integrable_mark_above ha hcut)
  filter_upwards [ae_integrable_deterministic hN (measurable_markAmplitude
    measurable_heatStableAmplitude measurableSet_Ioi) hiB] with ω hω
  have hNprod := hprod _ hω
  have hμprod := hprod _ hiB
  have swap (m : Measure (Atom (Fin d → ℝ))) [SFinite m] (hi : Integrable (uncurry G) (W.prod m)) :
      (∫ x, ∫ z, G x z ∂m ∂W) = ∫ z, B z ∂m := by
    rw [integral_integral_swap hi]
    simp_rw [(sec _).2]
  change c * (∫ x, (∫ z, markAmplitude (pointHeat t x) (Ioi a) z ∂N ω) -
    (∫ z, markAmplitude (pointHeat t x) (Ioi a) z ∂intensity d α) ∂W) = _
  rw [← integral_const_mul]
  simp_rw [mul_sub, ← integral_const_mul]
  change (∫ x, (∫ z, G x z ∂N ω) - (∫ z, G x z ∂intensity d α) ∂W) = _
  rw [integral_sub (f := fun x => ∫ z, G x z ∂N ω) (g := fun x => ∫ z, G x z ∂intensity d α) hNprod.integral_prod_left hμprod.integral_prod_left, swap _ hNprod, swap _ hμprod]
  rfl


/-- Integrating translated copies over a finite window costs at most the window mass
times the L¹ norm at the origin. -/
private lemma averaged_norm (W : Measure (Fin d → ℝ)) [IsFiniteMeasure W]
    (hN : SatisfiesMecke N P (intensity d α)) {D : Measure (Atom (Fin d → ℝ)) → ℝ}
    (hm : Measurable D) (c : ℝ) :
    eLpNorm (fun ω => c * ∫ x, D ((N ω).map (shiftEquiv (-x))) ∂W) 1 P ≤
      (‖c‖ₑ * W univ) * eLpNorm (fun ω => D (N ω)) 1 P := by
  have hj := hm.comp (shifted_meas N)
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun ω => c * ∫ x, D ((N ω).map (shiftEquiv (-x))) ∂W) (measurable_const.mul
    hj.stronglyMeasurable.integral_prod_left'.measurable).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm (f := fun ω => D (N ω)) (hm.comp N.measurable).aestronglyMeasurable]
  simp_rw [eNorm_mul]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  apply le_trans (mul_le_mul_right (lintegral_mono fun ω => eNorm_integral_le_lintegral_eNorm _) _)
  rw [lintegral_lintegral_swap (f := fun ω x => ‖D ((N ω).map (shiftEquiv (-x)))‖ₑ) (hj.eNorm.comp measurable_swap).aemeasurable]
  have he (x : Fin d → ℝ) := ((shift_law hN x hm).comp measurable_eNorm).lintegral_eq
  change ‖c‖ₑ * (∫⁻ x, ∫⁻ ω, ‖D ((N ω).map (shiftEquiv (-x)))‖ₑ ∂P ∂W) ≤ _
  simp_rw [show ∀ x : Fin d → ℝ, (∫⁻ ω, ‖D ((N ω).map (shiftEquiv (-x)))‖ₑ ∂P) =
    ∫⁻ ω, ‖D (N ω)‖ₑ ∂P from he]
  rw [lintegral_const]
  apply le_of_eq
  ac_rfl

private lemma averaged_version (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    {F : Measure (Atom (Fin d → ℝ)) → ℝ} (hm : Measurable F)
    (hF : IsDetStableIntegral N P α (pointHeat t 0) (fun ω => F (N ω))) {R : ℝ} (hR : 0 < R)
    (ht : 0 ≤ t) :
    IsDetStableIntegral N P α (heatStableAmplitude d α R t)
      (fun ω => R^(-(d:ℝ)/α) * ∫ x, F ((N ω).map (shiftEquiv (-x))) ∂boxMeasure d R) := by
  let W := boxMeasure d R
  let c := R^(-(d:ℝ)/α)
  have hfi := spatial_integrable W hN hm hF.integrable
  refine ⟨measurable_const.mul (hm.comp (shifted_meas N)).stronglyMeasurable.integral_prod_left'.measurable,
    hfi.integral_prod_right.const_mul _, ?_⟩
  have hlim := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ * W univ) hF.cutoff_l1
    (Or.inr (ENNReal.mul_ne_top (by finiteness) (measure_ne_top W univ)))
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha0
  let J := detMarkIntegral α (pointHeat (d := d) t 0) (Ioi a)
  have hJ : Measurable J := cut_meas α t ha0
  have hi : Integrable (pointHeat (d := d) t 0) := by
    simpa using integrable_pointHeat_pow (d := d) (p := 1) zero_lt_one (by simp [heatChaosGamma]) ht 0
  have hji := spatial_integrable W hN hJ (detMarkIntegral_integrable (point_meas t 0)
    measurableSet_Ioi hN (integrable_markAmplitude hi (integrable_mark_above ha ha0)))
  refine le_trans (le_of_eq (eLpNorm_congr_ae (g := fun ω => c * ∫ x,
    (J ((N ω).map (shiftEquiv (-x))) - F ((N ω).map (shiftEquiv (-x)))) ∂W) ?_)) ?_
  swap
  · exact averaged_norm W hN (D := fun m => J m - F m) (hJ.sub hm) c
  filter_upwards [cutoff_fubini (t := t) hN ha hR ha0, hji.prod_left_ae, hfi.prod_left_ae] with ω hω h1 h2
  rw [integral_sub h1 h2, mul_sub, ← hω]
  simp only [J, shift_cut, W, c]


/-- A measurable spatial version of the additive mild solution exists on the given
noise. For each positive radius its normalized cube average is the compensated
stable integral of the normalized heat window. -/
theorem exists_additive_field (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hdα : (d:ℝ)*(α-1)/2 < 1) (ht : 0 ≤ t)
    {β : ℝ} (hβ : 0 < β) :
    ∃ v : (Fin d → ℝ) → Ω → ℝ, Measurable (uncurry v) ∧
      (∀ x, IsDetStableIntegral N P α (fun q => β * pointHeat t x q) (v x)) ∧
      (∀ R, Integrable (uncurry v) ((boxMeasure d R).prod P)) ∧
      ∀ R : ℝ, 0 < R → IsDetStableIntegral N P α (heatStableAmplitude d α R t)
        (fun ω => (β * R^((d:ℝ)/α))⁻¹ * ∫ x, v x ω ∂boxMeasure d R) := by
  obtain ⟨F,hm,hF⟩ := origin_version hN ha ha2 hdα ht
  refine ⟨fun x ω => β * F ((N ω).map (shiftEquiv (-x))), measurable_const.mul
    (hm.comp (shifted_meas N)), fun x => (shifted_version hN hm hF x).const_mul β,
    fun R => (spatial_integrable (boxMeasure d R) hN hm hF.integrable).const_mul β, ?_⟩
  intro R hR
  have h := averaged_version hN ha hm hF hR ht
  have hc : (β * R^((d:ℝ)/α))⁻¹ * β = R^(-(d:ℝ)/α) := by
    rw [neg_div, Real.rpow_neg hR.le, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hβ.ne', mul_one]
  simpa only [integral_const_mul, ← mul_assoc, hc] using h

/-- Stochastic Fubini for any jointly measurable pointwise version of the additive
convolution. The only field hypothesis identifies the integrand at individual points. -/
theorem spatial_fubini (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hdα : (d:ℝ)*(α-1)/2 < 1) (ht : 0 ≤ t)
    {β : ℝ} (hβ : 0 < β) {v : (Fin d → ℝ) → Ω → ℝ} (hm : Measurable (uncurry v))
    (hv : ∀ x, IsDetStableIntegral N P α (fun q => β * pointHeat t x q) (v x))
    {R : ℝ} (hR : 0 < R) :
    IsDetStableIntegral N P α (heatStableAmplitude d α R t)
      (fun ω => (β * R^((d:ℝ)/α))⁻¹ * ∫ x, v x ω ∂boxMeasure d R) := by
  obtain ⟨u,hu,hux,_,hU⟩ := exists_additive_field hN ha ha2 hdα ht hβ
  have he := (Measure.ae_ae_comm (μ := boxMeasure d R) (ν := P)
    (p := fun x ω => u x ω = v x ω) (measurableSet_eq_fun hu hm)).mp
    (ae_of_all _ fun x => (hux x).ae_unique (hv x))
  have havg := he.mono fun ω h => congrArg ((β * R^((d:ℝ)/α))⁻¹ * ·) (integral_congr_ae h)
  have h := hU R hR
  refine ⟨measurable_const.mul hm.stronglyMeasurable.integral_prod_left.measurable,
    h.integrable.congr havg, h.cutoff_l1.congr' ?_⟩
  exact .of_forall fun a => eLpNorm_congr_ae (havg.mono fun ω e => congrArg
    (detMarkIntegral α (heatStableAmplitude d α R t) (Ioi a) (N ω) - ·) e)

/-- The unnormalized heat window, including the open time interval. -/
noncomputable def windowHeat (d : ℕ) (R t : ℝ) (q : SpaceTime d) : ℝ :=
  if q.1 ∈ Ioo 0 t then (phi (boxMeasure d R) t q.1 q.2).toReal else 0

private lemma normalized_window {R : ℝ} (hR : 0 < R) :
    heatStableAmplitude d α R t = fun q => R^(-(d:ℝ)/α) * windowHeat d R t q := by
  funext q
  by_cases h : q.1 ∈ Ioo 0 t <;>
    simp [heatStableAmplitude,windowHeat,h,comparisonKappa,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]

/-- In unnormalized form the spatial integral equals β times the integral of Φ_R
almost surely, for every choice of measurable versions on the given noise. -/
theorem integral_eq_beta_window (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hdα : (d:ℝ)*(α-1)/2 < 1) (ht : 0 ≤ t)
    {β : ℝ} (hβ : 0 < β) {v : (Fin d → ℝ) → Ω → ℝ} (hm : Measurable (uncurry v))
    (hv : ∀ x, IsDetStableIntegral N P α (fun q => β * pointHeat t x q) (v x))
    {R : ℝ} (hR : 0 < R) {Y : Ω → ℝ} (hY : IsDetStableIntegral N P α (windowHeat d R t) Y) :
    (fun ω => ∫ x, v x ω ∂boxMeasure d R) =ᵐ[P] fun ω => β * Y ω := by
  have h := spatial_fubini hN ha ha2 hdα ht hβ hm hv hR
  rw [normalized_window hR] at h
  filter_upwards [h.ae_unique (hY.const_mul _)] with ω he
  change (β * R^((d:ℝ)/α))⁻¹ * _ = R^(-(d:ℝ)/α) * Y ω at he
  rw [neg_div,Real.rpow_neg hR.le] at he
  have hr := (Real.rpow_pos_of_pos hR ((d:ℝ)/α)).ne'
  field_simp [hβ.ne',hr] at he
  linarith

end StablePAM.SectionFour.Additive
