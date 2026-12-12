import StablePAM.Comparison.ComparisonItoPrimitive
import StablePAM.Comparison.ComparisonItoJumps
import StablePAM.Solution.TimeSlice

/-! The integrable jump amplitude and predictable left-limit of the actual window integral. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
open scoped Topology
namespace StablePAM.SectionFour
open WindowFubini

abbrev WindowAtom (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

noncomputable def windowJump (α β a b R t : ℝ) (n : Measure (WindowAtom d)) (p : WindowAtom d) :=
  R ^ (-(d : ℝ)/α) / β * (stoppedWeight α β a b R t t n p).toReal

noncomputable def preWindowM (α β a b R t s : ℝ) (n : Measure (WindowAtom d)) :=
  let F := stoppedWeight α β a b R t t n
  let S := {p : WindowAtom d | p.1 < s}
  R ^ (-(d : ℝ)/α) / β * ((∫⁻ p in S, F p ∂n).toReal -
    (∫⁻ p in S, F p ∂intensity d α).toReal)

theorem measurable_windowWeight :
    Measurable fun v : Ω × WindowAtom d => stoppedWeight α β a b R t t (N v.1) v.2 := by
  have hφ := (phi_meas (boxMeasure d R) t).comp
    (by fun_prop : Measurable fun v : Ω × WindowAtom d => (v.2.1,v.2.2.1))
  have hu := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun v : Ω × WindowAtom d => ((v.2.1,v.2.2.1),v.1))
  exact Measurable.ite (measurableSet_Ioc.preimage (by fun_prop))
    (((measurable_weight _ _ _).comp (by fun_prop)).mul (hφ.mul hu)) measurable_const

theorem measurable_windowJump :
    Measurable fun v : Ω × WindowAtom d => windowJump α β a b R t (N v.1) v.2 :=
  measurable_const.mul measurable_windowWeight.ennreal_toReal

theorem windowWeight_add_dirac (n : Measure (WindowAtom d)) (p z : WindowAtom d) (hz : z.1 ≤ p.1) :
    stoppedWeight α β a b R t t (n + Measure.dirac p) z = stoppedWeight α β a b R t t n z := by
  unfold stoppedWeight
  rw [show cutoffSol α β a b (n + Measure.dirac p) (z.1,z.2.1) = cutoffSol α β a b n (z.1,z.2.1) from
    sol_add_dirac heat (weight β a b) 0 (fun _ => 1) _ n p _ hz]

theorem windowJump_add_dirac (n : Measure (WindowAtom d)) (p z : WindowAtom d) (hz : z.1 ≤ p.1) :
    windowJump α β a b R t (n + Measure.dirac p) z = windowJump α β a b R t n z := by
  simp [windowJump, windowWeight_add_dirac n p z hz]

theorem preWindowM_add_dirac (n : Measure (WindowAtom d)) (p : WindowAtom d) {s : ℝ} (hs : s ≤ p.1) :
    preWindowM α β a b R t s (n + Measure.dirac p) = preWindowM α β a b R t s n := by
  let S := {z : WindowAtom d | z.1 < s}
  have hS : MeasurableSet S := measurableSet_Iio.preimage measurable_fst
  have hp : p ∉ S := not_lt.mpr hs
  have he (ν : Measure (WindowAtom d)) :
      (∫⁻ z in S, stoppedWeight α β a b R t t (n + Measure.dirac p) z ∂ν) =
        ∫⁻ z in S, stoppedWeight α β a b R t t n z ∂ν := by
    apply setLIntegral_congr_fun hS
    intro z hz
    exact windowWeight_add_dirac n p z ((show z.1 < s from hz).le.trans hs)
  change _ * ((∫⁻ z in S, _ ∂(n + Measure.dirac p)).toReal - (∫⁻ z in S, _ ∂_).toReal) = _
  rw [Measure.restrict_add,lintegral_add_measure,show (Measure.dirac p).restrict S = 0 from Measure.restrict_eq_zero.mpr (by simp [Measure.dirac_apply' _ hS,hp]),lintegral_zero_measure,
    add_zero,he,he]
  rfl

set_option maxHeartbeats 1200000 in
theorem measurable_preWindowM :
    Measurable fun v : Ω × ℝ => preWindowM α β a b R t v.2 (N v.1) := by
  let K : Kernel (Ω × ℝ) (WindowAtom d) := N.comap (Prod.fst : Ω × ℝ → Ω) measurable_fst
  let f := fun v : (Ω × ℝ) × WindowAtom d => if v.2.1 < v.1.2 then
    stoppedWeight α β a b R t t (N v.1.1) v.2 else 0
  have hc : MeasurableSet {v : (Ω × ℝ) × WindowAtom d | v.2.1 < v.1.2} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_fst)
  have hF : Measurable f := Measurable.ite hc
    ((measurable_windowWeight (N := N) (α := α) (β := β) (a := a) (b := b) (R := R) (t := t)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    measurable_const
  have hS (s : ℝ) : MeasurableSet {z : WindowAtom d | z.1 < s} := measurableSet_Iio.preimage measurable_fst
  have h (v : Ω × ℝ) (ν : Measure (WindowAtom d)) :
      (∫⁻ z, f (v,z) ∂ν) = ∫⁻ z in {p : WindowAtom d | p.1 < v.2}, stoppedWeight α β a b R t t (N v.1) z ∂ν :=
    lintegral_indicator (hS v.2) _
  have hu := (hF.lintegral_kernel_prod_right' (κ := K)).ennreal_toReal
  have hv := (hF.lintegral_prod_right' (ν := intensity d α)).ennreal_toReal
  have H := (measurable_const (a := R ^ (-(d:ℝ)/α) / β)).mul (hu.sub hv)
  simpa only [Pi.mul_def,Pi.sub_def,preWindowM,K,Kernel.comap_apply,h] using H

theorem ae_compensatedM_primitives (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, let j := windowJump α β a b R t (N ω)
      Integrable j (N ω) ∧ Integrable j (intensity d α) ∧
      (∀ s, compensatedM α β a b R t (min s t) (N ω) =
        timePrimitive Prod.fst (N ω) j s - timePrimitive Prod.fst (intensity d α) j s) ∧
      (∀ s, preWindowM α β a b R t s (N ω) =
        timePrelimit Prod.fst (N ω) j s - timePrelimit Prod.fst (intensity d α) j s) := by
  filter_upwards [cutoffM_eq_compensated (R := R) hN hα hβ ha hab ht le_rfl] with ω hω
  let f := stoppedWeight α β a b R t t (N ω)
  let k := R ^ (-(d:ℝ)/α) / β
  have hf : Measurable f := measurable_windowWeight.comp
    (measurable_const.prodMk measurable_id : Measurable fun z : WindowAtom d => (ω,z))
  have hint (ν : Measure (WindowAtom d)) (hν : (∫⁻ z, f z ∂ν) < ∞) :
      Integrable (windowJump α β a b R t (N ω)) ν :=
    (integrable_toReal_of_lintegral_ne_top hf.aemeasurable hν.ne).const_mul _
  have he (ν : Measure (WindowAtom d)) (hν : (∫⁻ z, f z ∂ν) < ∞) (S : Set (WindowAtom d)) :
      (∫ z in S, windowJump α β a b R t (N ω) z ∂ν) = k * (∫⁻ z in S, f z ∂ν).toReal := by
    unfold windowJump
    rw [integral_const_mul, integral_toReal hf.aemeasurable (ae_restrict_of_ae (ae_lt_top hf hν.ne))]
  have hc (ν : Measure (WindowAtom d)) (s : ℝ) :
      (∫⁻ z in Prod.fst ⁻¹' Iic s, f z ∂ν) = ∫⁻ z, stoppedWeight α β a b R t (min s t) (N ω) z ∂ν := by
    rw [← lintegral_indicator (measurableSet_Iic.preimage measurable_fst)]
    apply lintegral_congr
    intro z
    by_cases hs : z.1 ≤ s <;> simp [f,stoppedWeight,indicator,mem_Ioc,le_min_iff,hs]
  refine ⟨hint _ hω.1,hint _ hω.2.1,?_,?_⟩
  · intro s
    unfold timePrimitive compensatedM
    rw [he _ hω.1,he _ hω.2.1,hc,hc,mul_sub]
  · intro s
    unfold timePrelimit preWindowM
    rw [he _ hω.1,he _ hω.2.1,mul_sub]
    rfl

/-- The predictable open-time integral is the actual pathwise left limit, simultaneously at
every time. At configuration-almost every point the jump equals its marked amplitude. -/
theorem ae_compensatedM_jumps (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, let X := fun s => compensatedM α β a b R t (min s t) (N ω)
      let Xm := fun s => preWindowM α β a b R t s (N ω)
      (∀ s, leftLim X s = Xm s) ∧
      (∀ᵐ p ∂N ω, X p.1 - Xm p.1 = windowJump α β a b R t (N ω) p) ∧
      (∀ᵐ s : ℝ, X s = Xm s) := by
  filter_upwards [ae_compensatedM_primitives (R := R) hN hα hβ ha hab ht,
    ae_noise_restrict_own_time hN] with ω H Hslice
  obtain ⟨hj,hi,hX,hL⟩ := H
  have e (s : ℝ) : compensatedM α β a b R t (min s t) (N ω) - preWindowM α β a b R t s (N ω) =
      ∫ z in {z : WindowAtom d | z.1 = s}, windowJump α β a b R t (N ω) z ∂N ω := by
    rw [hX,hL]
    have hn := timePrimitive_sub_prelimit measurable_fst hj s
    have hc := timePrimitive_sub_prelimit measurable_fst hi s
    have hz : (intensity d α).restrict (Prod.fst ⁻¹' {s}) = 0 :=
      Measure.restrict_eq_zero.mpr (time_slice_null α s)
    rw [hz,integral_zero_measure] at hc
    change _ = ∫ z in Prod.fst ⁻¹' {s}, _ ∂N ω
    linarith
  refine ⟨?_,?_,?_⟩
  · intro s
    apply leftLim_eq_of_tendsto
    simp only [hX,hL]
    exact (timePrimitive_left measurable_fst hj s).sub (timePrimitive_left measurable_fst hi s)
  · filter_upwards [Hslice] with p hp
    rw [e,hp,integral_dirac]
  · filter_upwards [ae_time_slice (N ω)] with s hs
    have hz : (N ω).restrict {z : WindowAtom d | z.1 = s} = 0 :=
      Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr hs)
    exact sub_eq_zero.mp (by simpa only [hz,integral_zero_measure] using e s)

end StablePAM.SectionFour
