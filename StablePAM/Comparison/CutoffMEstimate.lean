import StablePAM.Blocks.InsertedMass
import StablePAM.Moments.CriticalCutoffMoment
import StablePAM.Auxiliary.AmplitudeBound
import StablePAM.Solution.Version
import StablePAM.Auxiliary.SignedAmplitudeMoment

/-! The uniform first absolute moment of the deterministic-time observable in Section 4. -/
open MeasureTheory ProbabilityTheory Real ENNReal Set Function
namespace StablePAM.SectionFour
open WindowFubini

variable {d : ℕ}

private noncomputable def amplitude (α β a b R t l s k : ℝ) (q : ℝ × (Fin d → ℝ))
    (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  if q.1 ∈ Ioc l s then k * (phi (boxMeasure d R) t q.1 q.2).toReal *
    (cutoffSol α β a b (finitize (intensity d α) n) q).toReal else 0

private theorem amplitude_meas (α β a b R t l s k : ℝ) :
    Measurable (uncurry (amplitude (d := d) α β a b R t l s k)) := by
  unfold amplitude uncurry
  exact Measurable.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
    ((measurable_const.mul ((phi_meas (boxMeasure d R) t).comp measurable_fst).ennreal_toReal).mul
      (measurable_cutoffSol (N := finitize (intensity d α)) (α := α) (β := β)
        (a := a) (b := b)).ennreal_toReal) measurable_const

private theorem amplitude_pred (α β a b R t l s k : ℝ) (q : ℝ × (Fin d → ℝ)) (x : Atom (Fin d → ℝ))
    (n : Measure (Atom (Fin d → ℝ))) (htime : q.1 ≤ x.1) :
    amplitude α β a b R t l s k q (n + Measure.dirac x) = amplitude α β a b R t l s k q n := by
  obtain ⟨D, hD, h⟩ := finitize_add_dirac (intensity d α) n x
  unfold amplitude
  rw [h]
  rcases hD with rfl | rfl
  · rw [add_zero]
  · rw [show cutoffSol α β a b (finitize (intensity d α) n + Measure.dirac x) q =
        cutoffSol α β a b (finitize (intensity d α) n) q from
        sol_add_dirac heat (weight β a b) 0 (fun _ => 1) _ _ x q htime]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t l s k : ℝ}

private theorem window_volume (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    boxMeasure d R univ = ENNReal.ofReal ((2*R)^d) := by
  simp only [boxMeasure, Measure.restrict_apply_univ, Real.volume_Icc_pi,
    show R - -R = 2*R by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (show 0 ≤ 2*R by positivity)]

private theorem amplitude_nonneg (hk : 0 ≤ k) (q : ℝ × (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) :
    0 ≤ amplitude α β a b R t l s k q n := by unfold amplitude; split_ifs <;> positivity

omit [IsSFiniteKernel N] in
private theorem amplitude_space_time (hN : SatisfiesMecke N P (intensity d α)) (hk : 0 ≤ k)
    (hst : s ≤ t) {e : ℝ} (he : 1 ≤ e) (C : ℝ≥0∞)
    (hu : ∀ r ∈ Ioc l s, ∀ x, ∫⁻ ω, cutoffSol α β a b (N ω) (r,x) ^ e ∂P ≤ C) :
    (∫⁻ ω, (∫⁻ r, ∫⁻ x, ENNReal.ofReal ((amplitude α β a b R t l s k (r,x) (N ω)) ^ e)) ∂P) ≤
      ENNReal.ofReal (s-l) * (ENNReal.ofReal (k ^ e) * (boxMeasure d R univ * C)) := by
  let F := amplitude (d := d) α β a b R t l s k
  let v := fun ω (r : ℝ) (x : Fin d → ℝ) => ENNReal.ofReal ((F (r,x) (N ω)) ^ e)
  have hmeas : Measurable fun u : (Ω × ℝ) × (Fin d → ℝ) => v u.1.1 u.1.2 u.2 := by
    have h := (amplitude_meas (d := d) α β a b R t l s k).comp
      (by fun_prop : Measurable fun u : (Ω × ℝ) × (Fin d → ℝ) => ((u.1.2,u.2),N u.1.1))
    exact ENNReal.measurable_ofReal.comp (h.pow_const e)
  have hpoint (r) (hr : r ∈ Ioc l s) (hrt : r < t) (x : Fin d → ℝ) : (∫⁻ ω, v ω r x ∂P) ≤
      ENNReal.ofReal (k ^ e) * phi (boxMeasure d R) t r x * C := by
    let φ := phi (boxMeasure d R) t r x
    have hφ : φ ≤ 1 := phi_box_le_one R hrt x
    have coeff : ENNReal.ofReal ((k * φ.toReal) ^ e) ≤ ENNReal.ofReal (k ^ e) * φ := by
      rw [Real.mul_rpow hk ENNReal.toReal_nonneg, ENNReal.ofReal_mul (Real.rpow_nonneg hk _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_lt_one.trans_le he).le]
      apply mul_le_mul_right
      calc
        _ ≤ φ ^ e := ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans_le he).le
        _ ≤ φ := by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hφ he
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((k * φ.toReal)^e) * cutoffSol α β a b (N ω) (r,x)^e ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_finitize_eq hN] with ω hω
        dsimp only [v, F, amplitude, Prod.fst, Prod.snd]
        rw [ite_eq_left hr, hω, Real.mul_rpow (mul_nonneg hk ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hk ENNReal.toReal_nonneg) _),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_lt_one.trans_le he).le]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans_le he).le) _
      _ ≤ _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul' coeff (hu r hr x)
  change (∫⁻ ω, (∫⁻ r, ∫⁻ x, v ω r x) ∂P) ≤ _
  rw [lintegral_lintegral_swap (f := fun ω r => ∫⁻ x, v ω r x) hmeas.lintegral_prod_right'.aemeasurable]
  have htime : ∀ᵐ r : ℝ ∂volume, (∫⁻ ω, (∫⁻ x, v ω r x) ∂P) ≤ (Ioc l s).indicator
      (fun _ => ENNReal.ofReal (k ^ e) * (boxMeasure d R univ * C)) r := by
    filter_upwards [show ∀ᵐ r : ℝ ∂volume, r ≠ t from ae_iff.mpr (by simp)] with r hrt
    by_cases hr : r ∈ Ioc l s
    · have hrt := lt_of_le_of_ne (hr.2.trans hst) hrt
      rw [indicator_of_mem hr]
      have hm := hmeas.comp (by fun_prop : Measurable fun u : Ω × (Fin d → ℝ) => ((u.1,r),u.2))
      rw [lintegral_lintegral_swap (f := fun ω x => v ω r x) hm.aemeasurable]
      apply (lintegral_mono (hpoint r hr hrt)).trans
      have hφ := (phi_meas (boxMeasure d R) t).comp
        (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (r,x))
      have hmφ : (∫⁻ x, phi (boxMeasure d R) t r x) = boxMeasure d R univ := by
        have h := heatWindow_mass (d := d) R hrt.le
        rwa [heatWindow, ite_eq_right hrt.ne, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
      rw [lintegral_mul_const (f := fun x => ENNReal.ofReal (k ^ e) * phi (boxMeasure d R) t r x) _ (measurable_const.mul hφ), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hmφ, mul_assoc]
    · have hz (ω : Ω) (x : Fin d → ℝ) : v ω r x = 0 := by
        change ENNReal.ofReal ((amplitude α β a b R t l s k (r,x) (N ω)) ^ e) = 0
        unfold amplitude
        rw [ite_eq_right hr, Real.zero_rpow (zero_lt_one.trans_le he).ne', ENNReal.ofReal_zero]
      simp [hz, indicator_of_notMem hr]
  exact (lintegral_mono_ae htime).trans_eq (by rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
    mul_comm])

/-- Identify the finite signed integral with the predictable functional used by the moment estimates. -/
private theorem ae_compInt_amplitude (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, cutoffM α β a b R t s (N ω) =
      compInt (fun z n => bandMark a b (amplitude α β a b R t 0 s (R ^ (-(d : ℝ)/α)) (z.1,z.2.1) n) z.2.2)
        (intensity d α) (N ω) := by
  filter_upwards [cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab hs hst, ae_finitize_eq hN]
    with ω ⟨h₁,h₂,he⟩ hfin
  let k := R ^ (-(d : ℝ)/α) / β
  let f := stoppedWeight α β a b R t s (N ω)
  have hm : Measurable f := by
    have hu := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
      (by fun_prop : Measurable fun z : Atom (Fin d → ℝ) => ((z.1,z.2.1),ω))
    have hφ := (phi_meas (boxMeasure d R) t).comp
      (by fun_prop : Measurable fun z : Atom (Fin d → ℝ) => (z.1,z.2.1))
    exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      (((measurable_weight _ _ _).comp (measurable_snd.comp measurable_snd)).mul (hφ.mul hu)) measurable_const
  have hz (z : Atom (Fin d → ℝ)) : bandMark a b (amplitude α β a b R t 0 s (R ^ (-(d : ℝ)/α)) (z.1,z.2.1) (N ω)) z.2.2 =
      k * (f z).toReal := by
    by_cases ht' : z.1 ∈ Ioc 0 s <;> by_cases hb' : z.2.2 ∈ Ioc a b
    · simp only [bandMark, amplitude, ht', ite_true, hfin, indicator_of_mem hb', f, stoppedWeight,
        weight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hβ.le (ha.trans hb'.1).le), k]
      field_simp [hβ.ne']
    · simp [bandMark, f, stoppedWeight, ht', weight, indicator_of_notMem hb']
    · simp only [bandMark, indicator_of_mem hb', amplitude, ht', ite_false, zero_mul, f,
        stoppedWeight, ENNReal.toReal_zero, mul_zero]
    · simp only [bandMark, indicator_of_notMem hb', f, stoppedWeight, ht', ite_false, ENNReal.toReal_zero, mul_zero]
  rw [he]
  change k * ((∫⁻ z, f z ∂N ω).toReal - (∫⁻ z, f z ∂intensity d α).toReal) = _
  unfold compInt
  simp_rw [hz]
  rw [integral_const_mul, integral_const_mul, integral_toReal hm.aemeasurable (ae_lt_top hm h₁.ne),
    integral_toReal hm.aemeasurable (ae_lt_top hm h₂.ne), mul_sub]

private noncomputable def markedAmplitude (α β a b R t l s k : ℝ)
    (z : Atom (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  bandMark a b (amplitude α β a b R t l s k (z.1,z.2.1) n) z.2.2

private noncomputable def amplitudeMoment (α p V : ℝ) : ℝ :=
  1 + p * (2^p/(2-p) + 2^(p+1)/(p-1)) * (α/(p-α)*V) + 2*(α/(α-1)*V)

private noncomputable def fieldMoment (d : ℕ) (α p t : ℝ) : ℝ :=
  4 * exp (rate218 d (p-1) (α-1) (α/(p-α)) 1 * t)

private theorem interval_integrability (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hl : 0 ≤ l) (hst : s ≤ t) (hk : 0 ≤ k) :
    let G := markedAmplitude (d := d) α β a b R t l s k
    Measurable (uncurry G) ∧ IsPredictableFun G ∧
      (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
  let F := amplitude (d := d) α β a b R t l s k
  let v (e : ℝ) := ∫⁻ ω, (∫⁻ r, ∫⁻ x, ENNReal.ofReal (F (r,x) (N ω) ^ e)) ∂P
  have hF := amplitude_meas (d := d) α β a b R t l s k
  have hF0 := amplitude_nonneg (d := d) (R := R) (α := α) (β := β) (a := a) (b := b) (t := t) (l := l) (s := s) hk
  have hv1 : v 1 ≠ ∞ := by
    have h := amplitude_space_time (R := R) (l := l) (a := a) (b := b) (β := β) hN hk hst (e := 1) le_rfl 1
      (fun r hr x => by simpa using (lintegral_cutoffSol hN hα hβ ha hab (hl.trans hr.1.le) x).le)
    exact ne_top_of_le_ne_top (by finiteness) h
  let G := fun (z : Atom (Fin d → ℝ)) n => bandMark a b (F (z.1,z.2.1) n) z.2.2
  have hG : Measurable (uncurry G) := by
    have hx := hF.comp (by fun_prop : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      ((u.1.1,u.1.2.1),u.2))
    let E := {u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) | u.1.2.2 ∈ Ioc a b}
    have he : MeasurableSet E := measurableSet_Ioc.preimage (by fun_prop :
      Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) => u.1.2.2)
    have eqn : uncurry G = E.indicator (fun u => F (u.1.1,u.1.2.1) u.2 * u.1.2.2) := by
      funext u; rfl
    rw [eqn]
    exact (hx.mul (by fun_prop)).indicator he
  have hbnd (ω : Ω) (r : ℝ) (x : Fin d → ℝ) :
      (∫⁻ z, ‖G (r,x,z) (N ω)‖ₑ ∂levyMeasure α) ≤
        ENNReal.ofReal (mass α 1 a b) * ENNReal.ofReal ((F (r,x) (N ω))^ (1:ℝ)) := by
    let f := F (r,x) (N ω)
    have hz (z : ℝ) : ‖G (r,x,z) (N ω)‖ₑ = ENNReal.ofReal f * weight 1 a b z := by
      by_cases h : z ∈ Ioc a b
      · simp only [G, bandMark, weight, indicator_of_mem h, one_mul, f]
        have hf : 0 ≤ F (r,x) (N ω) := hF0 _ _
        rw [Real.eNorm_eq_ofReal (mul_nonneg hf (ha.trans h.1).le), ENNReal.ofReal_mul hf]
      · simp [G, bandMark, weight, indicator_of_notMem h]
    simp_rw [hz]
    rw [lintegral_const_mul _ (measurable_weight 1 a b), lintegral_weight hα zero_le_one ha hab, Real.rpow_one, mul_comm]
  have hL1 := lift_mark_bound (P := P) (C := ENNReal.ofReal (mass α 1 a b)) ENNReal.ofReal_ne_top
    (fun ω => (hG.comp (measurable_id.prodMk measurable_const)).eNorm) hbnd
  exact ⟨hG, fun z x n hx => congrArg (fun f => bandMark a b f z.2.2)
    (amplitude_pred α β a b R t l s k _ _ _ hx),
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv1) hL1⟩

private theorem interval_unit_bound (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hR : 0 < R) (hl : 0 ≤ l) (hls : l ≤ s) (hst : s ≤ t) (hk : 0 ≤ k)
    {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) (hlog : α * β ^ α * log b ≤ 1) :
    let G := markedAmplitude (d := d) α β a b R t l s k
    let V := (s-l) * (k^α * ((2*R)^d * fieldMoment d α p t))
    (∀ᵐ ω ∂P, Integrable (fun z => G z (N ω)) (N ω) ∧ Integrable (fun z => G z (N ω)) (intensity d α)) ∧
    (∫⁻ ω, ‖compInt G (intensity d α) (N ω)‖ₑ ∂P) ≤ ENNReal.ofReal (amplitudeMoment α p V) := by
  let F := amplitude (d := d) α β a b R t l s k
  let C := 4 * exp (rate218 d (p-1) (α-1) (α/(p-α)) 1 * t)
  let V := (s-l) * (k^α * ((2*R)^d * C))
  let v (e : ℝ) := ∫⁻ ω, (∫⁻ r, ∫⁻ x, ENNReal.ofReal (F (r,x) (N ω) ^ e)) ∂P
  have hα0 := zero_lt_one.trans hα
  have hp1 := hα.trans hp
  have hlen := sub_nonneg.mpr hls
  have hppos := hα0.trans hp
  have hpα := sub_pos.mpr hp
  have hpden := sub_pos.mpr hp2
  have hpone := sub_pos.mpr hp1
  have hαone := sub_pos.mpr hα
  have hab := ha1.trans hb
  have hF := amplitude_meas (d := d) α β a b R t l s k
  have hF0 := amplitude_nonneg (d := d) (R := R) (α := α) (β := β) (a := a) (b := b) (t := t) (l := l) (s := s) hk
  have hVraw := amplitude_space_time (R := R) (l := l) (a := a) (b := b) (β := β) hN hk hst hα.le (ENNReal.ofReal C)
    (fun r hr x => critical_field_uniform hN hα hβ.le hβ1 ha ha1 hb hp hp2 hpd hlog
      (r,x) (hl.trans hr.1.le) (hr.2.trans hst))
  have hV : v α ≤ ENNReal.ofReal V := by
    apply hVraw.trans
    rw [window_volume d hR.le, ← ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ 2*R) d),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hk α), ← ENNReal.ofReal_mul hlen]
  obtain ⟨hG,hpred,hint⟩ := interval_integrability (R := R) hN hα hβ.le ha hab hl hst hk
  have hbound := unit_amplitude_bound hN hα hp hp2 ha.le F hF hF0
    (amplitude_pred α β a b R t l s k) hint
  have hi := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hG (by simp) hpred hint
  refine ⟨hi, hbound.trans ?_⟩
  change _ ≤ ENNReal.ofReal (1 + p * (2^p/(2-p) + 2^(p+1)/(p-1)) * (α/(p-α)*V) + 2*(α/(α-1)*V))
  have hV0 : 0 ≤ V := by dsimp [V,C]; positivity
  have hcoef :
    0 ≤ p * (2^p/(2-p) + 2^(p+1)/(p-1)) := by positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add zero_le_one (by positivity)]
  simp only [ ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul hcoef, ENNReal.ofReal_mul (div_nonneg hα0.le (sub_nonneg.mpr hp.le)),
    ENNReal.ofReal_mul (div_nonneg hα0.le (sub_nonneg.mpr hα.le)), ENNReal.ofReal_ofNat]
  gcongr

private theorem box_normalization (d : ℕ) {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    (R ^ (-(d : ℝ)/α)) ^ α * (2*R)^d = (2:ℝ)^d := by
  rw [← Real.rpow_mul hR.le, div_mul_cancel₀ _ hα.ne', Real.rpow_neg hR.le, Real.rpow_natCast, mul_pow]
  field_simp

/-- A cutoff-independent constant for the stopped compensated integral. -/
noncomputable def firstMomentBound (d : ℕ) (α p t : ℝ) : ℝ :=
  amplitudeMoment α p (t * 2 ^ d * fieldMoment d α p t)

/-- A first absolute moment bound uniform in the two cutoffs, coupling, window size, and
deterministic time 0 ≤ s ≤ t. The displayed constant depends only on d, α, p and t. -/
theorem cutoffM_uniform_L1 (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) (hlog : α * β ^ α * log b ≤ 1) :
    (∫ ω, |cutoffM α β a b R t s (N ω)| ∂P) ≤ firstMomentBound d α p t := by
  let k := R ^ (-(d : ℝ)/α)
  have hk := Real.rpow_nonneg hR.le (-(d : ℝ)/α)
  have hα0 := zero_lt_one.trans hα
  have hc : k ^ α * (2*R)^d = (2:ℝ)^d := box_normalization d hα0 hR
  have hbound := (interval_unit_bound hN hα hβ hβ1 ha ha1 hb hR (l := 0) le_rfl hs hst hk hp hp2 hpd hlog).2
  have heq := ae_compInt_amplitude (R := R) hN hα hβ ha (ha1.trans hb) hR hs hst
  have hi := cutoffM_integrable (R := R) hN hα hβ.le ha (ha1.trans hb) hs hst
  have hpos : 0 ≤ fieldMoment d α p t := by unfold fieldMoment; positivity
  have hpp := hα0.trans hp
  have hd₁ := sub_pos.mpr hp
  have hd₂ := sub_pos.mpr hp2
  have hd₃ := sub_pos.mpr (hα.trans hp)
  have hd₄ := sub_pos.mpr hα
  have ht := hs.trans hst
  change (∫ ω, ‖cutoffM α β a b R t s (N ω)‖ ∂P) ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (by unfold firstMomentBound amplitudeMoment; positivity)).mp
  rw [ofReal_integral_norm_eq_lintegral_eNorm hi, lintegral_congr_ae (heq.mono fun ω h => congrArg (‖·‖ₑ) h)]
  apply hbound.trans
  change ENNReal.ofReal (amplitudeMoment α p ((s-0) * (k^α * ((2*R)^d * fieldMoment d α p t)))) ≤ _
  rw [sub_zero, ← mul_assoc (k^α), hc]
  apply ENNReal.ofReal_le_ofReal
  unfold firstMomentBound amplitudeMoment
  rw [mul_assoc t]
  gcongr


private theorem ae_scaled_increment (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (hl : 0 ≤ l) (hls : l ≤ s) (hst : s ≤ t) {A : ℝ} (hA : 0 < A) :
    ∀ᵐ ω ∂P, compensatedM α β a b R t s (N ω) - compensatedM α β a b R t l (N ω) =
      A * compInt (markedAmplitude α β a b R t l s (R ^ (-(d:ℝ)/α) / A)) (intensity d α) (N ω) := by
  let k := R ^ (-(d : ℝ)/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  let G := fun v => markedAmplitude (d := d) α β a b R t 0 v k
  let H := markedAmplitude (d := d) α β a b R t l s (k/A)
  have hs := hl.trans hls
  have hlt := hls.trans hst
  have integrable_at {v : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t) :=
    interval_integrability (l := 0) (R := R) hN hα hβ.le ha hab le_rfl hvt hk
  have ae_int {v : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t) :
      ∀ᵐ ω ∂P, Integrable (fun z => G v z (N ω)) (N ω) ∧ Integrable (fun z => G v z (N ω)) (intensity d α) := by
    obtain ⟨hm,hp,hi⟩ := integrable_at hv hvt
    exact ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hm (by simp) hp hi
  have hsint := ae_int hs hst
  have hlint := ae_int hl hlt
  have hscale (z : Atom (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) :
      G s z n - G l z n = A * H z n := by
    by_cases hb' : z.2.2 ∈ Ioc a b
    swap
    · simp [G,H,markedAmplitude,bandMark,indicator_of_notMem hb']
    simp only [G,H,markedAmplitude,bandMark,indicator_of_mem hb',amplitude]
    by_cases h₁ : z.1 ∈ Ioc 0 l
    · have h₂ : z.1 ∈ Ioc 0 s := ⟨h₁.1,h₁.2.trans hls⟩
      have h₃ : z.1 ∉ Ioc l s := fun h => (not_lt_of_ge h₁.2) h.1
      simp [h₁,h₂,h₃]
    by_cases h₂ : z.1 ∈ Ioc 0 s
    · have h₃ : z.1 ∈ Ioc l s := ⟨lt_of_not_ge (fun h => h₁ ⟨h₂.1,h⟩),h₂.2⟩
      simp only [h₁,h₂,h₃,ite_false,ite_true,zero_mul,sub_zero]
      field_simp [hA.ne']
    · have h₃ : z.1 ∉ Ioc l s := fun h => h₂ ⟨hl.trans_lt h.1,h.2⟩
      simp [h₁,h₂,h₃]
  let D := fun ω => compensatedM α β a b R t s (N ω) - compensatedM α β a b R t l (N ω)
  change D =ᵐ[P] fun ω => A * compInt H (intensity d α) (N ω)
  filter_upwards [cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab hs hst,
    cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab hl hlt, hsint, hlint,
    ae_compInt_amplitude (R := R) hN hα hβ ha hab hR hs hst,
    ae_compInt_amplitude (R := R) hN hα hβ ha hab hR hl hlt] with ω h₁ h₂ hi hj he hf
  change cutoffM _ _ _ _ _ _ _ _ = compInt (G s) _ _ at he
  change cutoffM _ _ _ _ _ _ _ _ = compInt (G l) _ _ at hf
  change compensatedM _ _ _ _ _ _ _ _ - compensatedM _ _ _ _ _ _ _ _ = _
  rw [← h₁.2.2, ← h₂.2.2, he, hf, ← compInt_sub hi.1 hj.1 hi.2 hj.2]
  change compInt (fun z n => G s z n - G l z n) _ _ = _
  rw [show (fun z n => G s z n - G l z n) = (fun z n => A * H z n) from funext fun z => funext (hscale z)]
  unfold compInt
  rw [integral_const_mul, integral_const_mul, mul_sub]

/-- Constant for the L¹ modulus in the time variable. -/
noncomputable def incrementMomentBound (d : ℕ) (α p t : ℝ) : ℝ :=
  amplitudeMoment α p (2 ^ d * fieldMoment d α p t)

/-- For two deterministic times in the closed horizon, the actual compensated integral
has the time-increment bound C (s-l)^(1/α), uniformly in the band and in R. -/
theorem compensatedM_increment_L1 (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hR : 0 < R) (hl : 0 ≤ l) (hls : l ≤ s) (hst : s ≤ t) {p : ℝ}
    (hp : α < p) (hp2 : p < 2) (hpd : (d : ℝ) * (p-1)/2 < 1)
    (hlog : α * β ^ α * log b ≤ 1) :
    (∫ ω, |compensatedM α β a b R t s (N ω) - compensatedM α β a b R t l (N ω)| ∂P) ≤
      (s-l) ^ (1/α) * incrementMomentBound d α p t := by
  have hα0 := zero_lt_one.trans hα
  rcases hls.lt_or_eq with hls | rfl
  swap
  · simp [Real.zero_rpow (inv_ne_zero hα0.ne')]
  let k := R ^ (-(d : ℝ)/α)
  let A := (s-l) ^ (1/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hlen := sub_pos.mpr hls
  have hA : 0 < A := Real.rpow_pos_of_pos hlen _
  have hAα : A ^ α = s-l := by
    rw [show A = _ from rfl, ← Real.rpow_mul hlen.le, div_mul_cancel₀ _ hα0.ne', Real.rpow_one]
  let H := markedAmplitude (d := d) α β a b R t l s (k/A)
  have hs := hl.trans hls.le
  have hlt := hls.le.trans hst
  have hab := ha1.trans hb
  have hbound := (interval_unit_bound hN hα hβ hβ1 ha ha1 hb hR hl hls.le hst (div_nonneg hk hA.le)
    hp hp2 hpd hlog).2
  let D := fun ω => compensatedM α β a b R t s (N ω) - compensatedM α β a b R t l (N ω)
  have heq : D =ᵐ[P] fun ω => A * compInt H (intensity d α) (N ω) :=
    ae_scaled_increment hN hα hβ ha hab hR hl hls.le hst hA
  have hDi : Integrable D P := by
    have eu := (cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab hs hst).mono (fun ω h => h.2.2)
    have el := (cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab hl hlt).mono (fun ω h => h.2.2)
    exact ((cutoffM_integrable hN hα hβ.le ha hab hs hst).congr eu).sub
      ((cutoffM_integrable hN hα hβ.le ha hab hl hlt).congr el)
  have hcancel : (s-l) * ((k/A)^α * ((2*R)^d * fieldMoment d α p t)) =
      2^d * fieldMoment d α p t := by
    rw [Real.div_rpow hk hA.le, hAα]
    calc
      _ = (k^α * (2*R)^d) * fieldMoment d α p t := by field_simp [hlen.ne']
      _ = _ := by rw [show k^α * (2*R)^d = (2:ℝ)^d from box_normalization d hα0 hR]
  rw [hcancel] at hbound
  have hpos : 0 ≤ incrementMomentBound d α p t := by
    have hp0 := hα0.trans hp
    have hd₁ := sub_pos.mpr hp
    have hd₂ := sub_pos.mpr hp2
    have hd₃ := sub_pos.mpr (hα.trans hp)
    have hd₄ := sub_pos.mpr hα
    unfold incrementMomentBound amplitudeMoment fieldMoment
    positivity
  change (∫ ω, ‖D ω‖ ∂P) ≤ A * incrementMomentBound d α p t
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA.le hpos)).mp
  rw [ofReal_integral_norm_eq_lintegral_eNorm hDi,
    lintegral_congr_ae (heq.mono fun ω h => congrArg (‖·‖ₑ) h)]
  simp_rw [eNorm_mul, Real.eNorm_eq_ofReal hA.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hA.le]
  exact mul_le_mul_right hbound _

/-- Testing a time increment against a past event gives zero. Future insertions leave the
event unchanged. Only finite-band first moments are needed for this identity. -/
theorem compensatedM_setIntegral_increment (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (hl : 0 ≤ l) (hls : l ≤ s) (hst : s ≤ t)
    (B : Set (Measure (Atom (Fin d → ℝ)))) (hB : MeasurableSet B)
    (hPast : ∀ z : Atom (Fin d → ℝ), l < z.1 → ∀ n, (n + Measure.dirac z ∈ B ↔ n ∈ B)) :
    ∫ ω in {ω | N ω ∈ B}, compensatedM α β a b R t s (N ω) - compensatedM α β a b R t l (N ω) ∂P = 0 := by
  classical
  let k := R ^ (-(d : ℝ)/α)
  let G := markedAmplitude (d := d) α β a b R t l s k
  let J := fun (z : Atom (Fin d → ℝ)) n => if n ∈ B then G z n else 0
  obtain ⟨hm,hpr,hi⟩ := interval_integrability (R := R) hN hα hβ.le ha hab hl hst
    (show 0 ≤ k from Real.rpow_nonneg hR.le _)
  have hJ : Measurable (uncurry J) := Measurable.ite (hB.preimage measurable_snd) hm measurable_const
  have hJp : IsPredictableFun J := by
    intro z x n hx
    by_cases h : l < z.1
    · simp only [J, hPast x (h.trans_le hx) n, show G z (n + Measure.dirac x) = G z n from hpr _ _ _ hx]
    · have hz : z.1 ∉ Ioc l s := fun hr => h hr.1
      by_cases hb' : z.2.2 ∈ Ioc a b <;> simp [J,G,markedAmplitude,bandMark,amplitude,h,hb']
  have hJi := ne_top_of_le_ne_top hi (lintegral_mono fun ω => lintegral_mono fun z =>
    show ‖J z (N ω)‖ₑ ≤ ‖G z (N ω)‖ₑ by dsimp [J]; split <;> simp)
  have hz := integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ) hJ (by simp) hJp hJi
  have he : ∀ᵐ ω ∂P, compensatedM α β a b R t s (N ω) - compensatedM α β a b R t l (N ω) =
      compInt G (intensity d α) (N ω) := by
    simpa only [div_one,one_mul] using ae_scaled_increment hN hα hβ ha hab hR hl hls hst zero_lt_one
  have hE : MeasurableSet {ω | N ω ∈ B} := hB.preimage N.measurable
  rw [← integral_indicator hE, ← hz]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  by_cases h : N ω ∈ B <;> simp [indicator,compInt,J,h] at hω ⊢
  exact hω

/-- For any finite cap on the critical mark moment, one constant bounds
all deterministic times of the compensated cutoff martingale in Lᵠ. -/
theorem compensatedM_uniform_Lq_bounded {d : ℕ} {α p q t : ℝ} (hα : 1<α)
    (hp : α<p) (hp2 : p<2) (hpd : (d:ℝ)*(p-1)/2<1) (hq : 1<q) (hqa : q<α) (ht : 0<t) {L : ℝ} (hL : 0≤L) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R a b s : ℝ}, 0<β → β≤1 → 0<R → 0<a → a≤1 → 1≤b →
    α*β^α*log b≤L → 0≤s → s≤t → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    eLpNorm (fun ω => compensatedM α β a b R t s (N ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal C := by
  let D := 4*exp (rate218 d (p-1) (α-1) (α/(p-α)) L*t)
  have hD : 0≤D := by dsimp [D]; positivity
  let V := t*(2^d*D)
  have hV0 : 0≤V := by dsimp [V]; positivity
  have hα0 := zero_lt_one.trans hα
  have hC := signedAmplitudeQConstant_pos hα (hp.trans hp2) hq hqa
  refine ⟨signedAmplitudeQConstant α q * V^(1/α),by positivity,?_⟩
  intro β R a b s hβ hβ1 hR ha ha1 hb hlog hs hst Ω _ P _ N _ hN
  let k := R^(-(d:ℝ)/α)
  have hk : 0≤k := Real.rpow_nonneg hR.le _
  let F := amplitude (d := d) α β a b R t 0 s k
  have hF0 := amplitude_nonneg (d := d) (α := α) (β := β) (a := a) (b := b)
    (R := R) (t := t) (l := 0) (s := s) hk
  have hraw := amplitude_space_time (R := R) (l := 0) (a := a) (b := b) (β := β) hN hk (s := s) hst
    hα.le (ENNReal.ofReal D) (fun r hr x => critical_field_uniform_bounded hN hα hβ.le hβ1 ha ha1 hb hp hp2 hpd hL hlog
      (r,x) hr.1.le (hr.2.trans hst))
  have hV : signedAmplitudeMoment P N α F ≤ ENNReal.ofReal V := by
    simp only [signedAmplitudeMoment,F,abs_of_nonneg (hF0 _ _)]
    apply hraw.trans
    rw [sub_zero,window_volume d hR.le,← ENNReal.ofReal_mul (by positivity : 0≤(2*R)^d),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hk _),← ENNReal.ofReal_mul hs]
    dsimp only [V]; rw [← mul_assoc (k^α),box_normalization d hα0 hR]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hst (by positivity))
  obtain ⟨_,_,hint⟩ := interval_integrability (R := R) hN hα hβ.le ha (ha1.trans hb) (l := 0) le_rfl (s := s) hst hk
  have H := signed_amplitude_q_bound hN hα (hp.trans hp2) hq hqa measurableSet_Ioc F (amplitude_meas ..)
    (amplitude_pred α β a b R t 0 s k) hint
  have hEq : (fun ω => compensatedM α β a b R t s (N ω)) =ᵐ[P] fun ω => compInt (signedAmplitudeField (Ioc a b) F) (intensity d α) (N ω) := by
    filter_upwards [ae_compInt_amplitude hN hα hβ ha (ha1.trans hb) hR hs hst,
      cutoffM_eq_compensated hN hα hβ.le ha (ha1.trans hb) hs hst] with ω h₁ h₂
    exact h₂.2.2.symm.trans h₁
  rw [eLpNorm_congr_ae hEq,ENNReal.ofReal_mul hC.le,← ENNReal.ofReal_rpow_of_nonneg hV0 (one_div_pos.mpr hα0).le]
  exact H.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hV (one_div_pos.mpr hα0).le))

/-- Uniform q-th moment of the terminal compensated PAM observable, for 1<q<α.
The cutoff and the radius do not enter the constant. -/
theorem compensatedM_terminal_uniform_Lq {d : ℕ} {α p q t : ℝ} (hα : 1<α)
    (hp : α<p) (hp2 : p<2) (hpd : (d:ℝ)*(p-1)/2<1) (hq : 1<q) (hqa : q<α) (ht : 0<t) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R a b : ℝ}, 0<β → β≤1 → 0<R → 0<a → a≤1 → 1≤b →
    α*β^α*log b≤1 → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    eLpNorm (fun ω => compensatedM α β a b R t t (N ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,H⟩ := compensatedM_uniform_Lq_bounded (d := d) hα hp hp2 hpd hq hqa ht zero_le_one
  refine ⟨C,hC,?_⟩
  intro β R a b hβ hβ1 hR ha ha1 hb hm Ω _ P _ N _ hN
  exact H hβ hβ1 hR ha ha1 hb hm ht.le le_rfl hN

end StablePAM.SectionFour
