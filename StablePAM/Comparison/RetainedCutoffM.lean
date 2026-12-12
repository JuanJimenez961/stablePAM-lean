import StablePAM.Comparison.CutoffMEstimate
import StablePAM.Comparison.RetainedMecke

/-! Transfer of the deterministic-time identity through Mecke insertion, and the
retained-atom lower bound for the manuscript's compensated integral. -/
open MeasureTheory ProbabilityTheory Set ENNReal Real
open scoped Classical
namespace StablePAM.SectionFour
open WindowFubini

/-- An almost-sure configuration property survives insertion for intensity-almost every
point, provided the evaluations before and after insertion are measurable. -/
theorem ae_insert_of_mecke {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [SFinite P] {μ : Measure S} {N : Kernel Ω S} (hN : SatisfiesMecke N P μ)
    (B : Measure S → Prop) (hB : MeasurableSet {ω | B (N ω)})
    (hA : MeasurableSet {v : S × Ω | B (N v.2 + Measure.dirac v.1)})
    (h : ∀ᵐ ω ∂P, B (N ω)) :
    ∀ᵐ z ∂μ, ∀ᵐ ω ∂P, B (N ω + Measure.dirac z) := by
  classical
  let f := fun (_ : S) (n : Measure S) => if B n then (0 : ℝ≥0∞) else 1
  have ha : Measurable fun v : S × Ω => f v.1 (N v.2 + Measure.dirac v.1) :=
    Measurable.ite hA measurable_const measurable_const
  have heq := hN.mecke f (Measurable.ite (hB.preimage measurable_snd) measurable_const measurable_const) ha
  have hz : (∫⁻ ω, ∫⁻ z, f z (N ω) ∂N ω ∂P) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [h] with ω hω
    simp [f, hω]
  rw [heq] at hz
  filter_upwards [(lintegral_eq_zero_iff ha.lintegral_prod_right').mp hz] with z hzero
  have hm := ha.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (z,ω))
  filter_upwards [(lintegral_eq_zero_iff hm).mp hzero] with ω hω
  simpa [f] using hω

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t s : ℝ}

private theorem measurable_stoppedWeight :
    Measurable fun v : Ω × Atom (Fin d → ℝ) => stoppedWeight α β a b R t s (N v.1) v.2 := by
  have hφ := (phi_meas (boxMeasure d R) t).comp
    (by fun_prop : Measurable fun v : Ω × Atom (Fin d → ℝ) => (v.2.1,v.2.2.1))
  have hu := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun v : Ω × Atom (Fin d → ℝ) => ((v.2.1,v.2.2.1),v.1))
  exact Measurable.ite (measurableSet_Ioc.preimage (by fun_prop))
    (((measurable_weight _ _ _).comp (by fun_prop)).mul (hφ.mul hu)) measurable_const

theorem measurable_compensatedM : Measurable fun ω => compensatedM α β a b R t s (N ω) := by
  have hm := measurable_stoppedWeight (N := N) (α := α) (β := β) (a := a) (b := b)
    (R := R) (t := t) (s := s)
  exact measurable_const.mul ((hm.lintegral_kernel_prod_right' (κ := N)).ennreal_toReal.sub
    (hm.lintegral_prod_right' (ν := intensity d α)).ennreal_toReal)

/-- Expected total mass of the two positive integrals before applying R^(-d/α)/β.
In particular the finite-variation argument only requires the first moment on the mark band. -/
theorem stoppedWeight_combined_mean (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hst : s ≤ t) :
    let f := stoppedWeight (d := d) α β a b R t s
    (∫⁻ ω, ∫⁻ z, f (N ω) z ∂(N ω + intensity d α) ∂P) =
      2 * (ENNReal.ofReal (mass α β a b) * (ENNReal.ofReal s * boxMeasure d R univ)) := by
  let f := stoppedWeight (d := d) α β a b R t s
  let W := heatWindow (d := d) R t s
  let _ : IsFiniteMeasure W := ⟨by rw [show W univ = _ from heatWindow_mass R hst]; exact measure_lt_top _ _⟩
  have hm := measurable_stoppedWeight (N := N) (α := α) (β := β) (a := a) (b := b)
    (R := R) (t := t) (s := s)
  have hm' : Measurable fun v : Atom (Fin d → ℝ) × Ω => f (N v.2) v.1 := hm.comp measurable_swap
  have hpred (n : Measure (Atom (Fin d → ℝ))) (z : Atom (Fin d → ℝ)) : f (n + Measure.dirac z) z = f n z := by
    unfold f stoppedWeight
    rw [show cutoffSol α β a b (n + Measure.dirac z) (z.1,z.2.1) = cutoffSol α β a b n (z.1,z.2.1) from
      sol_add_dirac heat (weight β a b) 0 (fun _ => 1) _ n z _ le_rfl]
  have he := hN.mecke (fun z n => f n z) hm' (by simpa only [hpred] using hm')
  simp_rw [hpred] at he
  rw [lintegral_lintegral_swap (f := fun z ω => f (N ω) z) hm'.aemeasurable] at he
  have hcomp := mean_comp (α := α) (U := fun q ω => cutoffSol α β a b (N ω) q) (t := s) W
    (measurable_weight β a b) measurable_cutoffSol (fun r w hr => lintegral_cutoffSol hN hα hβ ha hab hr w)
  have hsame (ω : Ω) : (∫⁻ z, integrand W s (weight β a b) (cutoffSol α β a b (N ω)) z ∂intensity d α) =
      ∫⁻ z, f (N ω) z ∂intensity d α := by
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ z : Atom (Fin d → ℝ) ∂intensity d α, z.1 ≠ s from
      ae_iff.mpr (by simpa using time_slice_null (d := d) α s)] with z hz
    by_cases h : z.1 ∈ Ioc 0 s
    · have hlt := lt_of_le_of_ne h.2 hz
      simp [integrand,f,stoppedWeight,W,h,h.1,hlt,heatWindow_semigroup R hlt hst]
    · have hn : ¬ (0 < z.1 ∧ z.1 < s) := fun hh => h ⟨hh.1,hh.2.le⟩
      simp [integrand,f,stoppedWeight,h,hn]
  rw [lintegral_congr hsame, lintegral_weight hα hβ ha hab, Real.volume_Ioo, sub_zero,
    show W univ = _ from heatWindow_mass R hst] at hcomp
  change (∫⁻ ω, ∫⁻ z, f (N ω) z ∂(N ω + intensity d α) ∂P) = _
  simp_rw [lintegral_add_measure]
  rw [lintegral_add_left (hm.lintegral_kernel_prod_right' (κ := N)),he,hcomp,two_mul]

private def finiteIdentity (α β a b R t s : ℝ) (n : Measure (Atom (Fin d → ℝ))) : Prop :=
  let F := stoppedWeight α β a b R t s n
  (∫⁻ z, F z ∂n) < ∞ ∧ (∫⁻ z, F z ∂intensity d α) < ∞ ∧
    cutoffM α β a b R t s n = compensatedM α β a b R t s n

private theorem measurable_finiteIdentity :
    MeasurableSet {ω | finiteIdentity α β a b R t s (N ω)} := by
  have hm := measurable_stoppedWeight (N := N) (α := α) (β := β) (a := a) (b := b)
    (R := R) (t := t) (s := s)
  exact (measurableSet_lt (hm.lintegral_kernel_prod_right' (κ := N)) measurable_const).inter
    ((measurableSet_lt (hm.lintegral_prod_right' (ν := intensity d α)) measurable_const).inter
      (measurableSet_eq_fun (measurable_cutoffM _ _ _ _ _ _ _) measurable_compensatedM))

private noncomputable abbrev insertKernel (N : Kernel Ω (Atom (Fin d → ℝ))) :=
  N.comap (Prod.snd : Atom (Fin d → ℝ) × Ω → Ω) measurable_snd +
    Kernel.deterministic (Prod.fst : Atom (Fin d → ℝ) × Ω → _) measurable_fst

/-- The two positive integrals are finite on the inserted configuration and the two
representations of M agree there, with the order of almost-everywhere quantifiers in the paper. -/
theorem cutoffM_eq_compensated_insert (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ z ∂intensity d α, ∀ᵐ ω ∂P, let n := N ω + Measure.dirac z
      let F := stoppedWeight α β a b R t s n
      (∫⁻ u, F u ∂n) < ∞ ∧ (∫⁻ u, F u ∂intensity d α) < ∞ ∧
        cutoffM α β a b R t s n = compensatedM α β a b R t s n := by
  apply ae_insert_of_mecke hN (finiteIdentity α β a b R t s) measurable_finiteIdentity
  · simpa only [insertKernel, add_apply, Kernel.comap_apply, Kernel.deterministic_apply]
      using measurable_finiteIdentity (N := insertKernel N) (α := α) (β := β) (a := a)
        (b := b) (R := R) (t := t) (s := s)
  · exact cutoffM_eq_compensated hN hα hβ ha hab hs hst

/-- Exact add-one value and mean for the original compensated integral on (0,s]. -/
theorem compensatedM_add_one (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ z ∂intensity d α, 0 < z.1 → z.1 < s → z.2.2 ∈ Ioc a b →
      let D := fun ω => compensatedM α β a b R t s (N ω + Measure.dirac z) - compensatedM α β a b R t s (N ω)
      (∀ᵐ ω ∂P, D ω = R ^ (-(d : ℝ)/α) * z.2.2 * (response α β a b R t s z.1 z.2.1 (N ω)).toReal) ∧
      (∀ᵐ ω ∂P, 0 ≤ D ω) ∧ Integrable D P ∧
      (∫ ω, D ω ∂P) = R ^ (-(d : ℝ)/α) * z.2.2 * (phi (boxMeasure d R) t z.1 z.2.1).toReal ∧
      (∫ ω, D ω ∂P) ≤ R ^ (-(d : ℝ)/α) * z.2.2 := by
  filter_upwards [cutoffM_eq_compensated_insert (R := R) hN hα hβ.le ha hab hs hst] with z hz
  intro hr hrs hmark
  have he := (hz.and (cutoffM_eq_compensated (R := R) hN hα hβ.le ha hab hs hst)).mono
    (fun ω h => congrArg₂ (· - ·) h.1.2.2 h.2.2.2)
  obtain ⟨hpoint,hpositive,hi,hm,hb⟩ := cutoffM_add_one hN hα hβ ha hab hR z hr hrs hst hmark
  exact ⟨(he.and hpoint).mono (fun ω h => h.1.symm.trans h.2),
    (he.and hpositive).mono (fun ω h => h.2.trans_eq h.1),
    hi.congr he, (integral_congr_ae he).symm.trans hm, (integral_congr_ae he).symm.le.trans hb⟩


/-- The full deterministic-time uniform bound in the compensated-integral representation. -/
theorem compensatedM_uniform_L1 (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) (hlog : α * β ^ α * log b ≤ 1) :
    Integrable (fun ω => compensatedM α β a b R t s (N ω)) P ∧
    (∫ ω, |compensatedM α β a b R t s (N ω)| ∂P) ≤ firstMomentBound d α p t := by
  have he := (cutoffM_eq_compensated (R := R) hN hα hβ.le ha (ha1.trans hb) hs hst).mono
    (fun ω h => h.2.2)
  refine ⟨(cutoffM_integrable (R := R) hN hα hβ.le ha (ha1.trans hb) hs hst).congr he, ?_⟩
  rw [← integral_congr_ae (he.mono fun ω h => congrArg abs h)]
  exact cutoffM_uniform_L1 hN hα hβ hβ1 ha ha1 hb hR hs hst hp hp2 hpd hlog

/-- A deterministic-time first absolute moment bound uniform over every finite large-mark budget. -/
theorem compensatedM_uniform_L1_bounded {d : ℕ} {α p t Λ : ℝ} (hα : 1<α)
    (hp : α<p) (hp2 : p<2) (hpd : (d:ℝ)*(p-1)/2<1) (ht : 0<t) (hΛ : 0≤Λ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R a b s : ℝ}, 0<β → β≤1 → 0<R → 0<a → a≤1 → 1≤b →
    α*β^α*log b≤Λ → 0≤s → s≤t → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    Integrable (fun ω => compensatedM α β a b R t s (N ω)) P ∧
    (∫ ω, |compensatedM α β a b R t s (N ω)| ∂P) ≤ C := by
  let q := (1+α)/2
  have hq : 1<q := by dsimp [q]; linarith
  have hqa : q<α := by dsimp [q]; linarith
  obtain ⟨C,hC,H⟩ := compensatedM_uniform_Lq_bounded hα hp hp2 hpd hq hqa ht hΛ
  refine ⟨C,hC,?_⟩
  intro β R a b s hβ hβ1 hR ha ha1 hb hlog hs hst Ω _ P _ N _ hN
  let M := fun ω => compensatedM α β a b R t s (N ω)
  have hm : Measurable M := measurable_compensatedM
  have hnorm : eLpNorm M 1 P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hq.le : 1≤ENNReal.ofReal q)).trans
      (H hβ hβ1 hR ha ha1 hb hlog hs hst hN)
  have hi := memLp_one_iff_integrable.mp (show MemLp M 1 P from hnorm.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  change ENNReal.ofReal (∫ ω, ‖M ω‖ ∂P) ≤ _
  rw [ofReal_integral_norm_eq_lintegral_eNorm hi,←eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  exact hnorm

/-- The retained band in the manuscript lies below R^(7/(8α)). Its expected add-one
cost is at most R^(-1/(8α)) in every positive dimension. -/
theorem retained_mark_scale {d : ℕ} (hd : 1 ≤ d) {R α β : ℝ} (hR : 1 ≤ R) (hα : 0 < α)
    (hβ : R ^ (-(3 / (4*α))) ≤ β) :
    R ^ (1/(8*α)) / β ≤ R ^ (7/(8*α)) ∧
    R ^ (-(d : ℝ)/α) * (R ^ (1/(8*α)) / β) ≤ R ^ (-(1/(8*α))) := by
  have hR0 := zero_lt_one.trans_le hR
  have hβ0 := (Real.rpow_pos_of_pos hR0 _).trans_le hβ
  have hmark : R ^ (1/(8*α)) / β ≤ R ^ (7/(8*α)) := by
    rw [div_le_iff₀ hβ0]
    calc
      _ = R ^ (7/(8*α)) * R ^ (-(3/(4*α))) := by
        rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ (Real.rpow_nonneg hR0.le _)
  refine ⟨hmark, (mul_le_mul_of_nonneg_left hmark (Real.rpow_nonneg hR0.le _)).trans ?_⟩
  rw [← Real.rpow_add hR0]
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  field_simp [hα.ne']
  linarith

section Retained
variable {ι K₀ K c e : ℝ} {q : ℝ × (Fin d → ℝ)}
local notation "W" => retainedWeight α β t (K₀ / β) (R ^ ι / β) (Prod.snd q)
local notation "G" => retainedGood α β a q
local notation "C" => markPsi α 2 / 2 ^ α * c ^ α
local notation "Y" => fun ω => markPsi α (ENNReal.toReal (cutoffSol α β a b (N ω) q))
local notation "M" => compensatedM α β a b R t (Prod.fst q)

/-- The retained Mecke lower bound from an integrable martingale with first absolute
moment bounded by J and the two retained-coefficient estimates. -/
theorem retained_compensatedM_lower_of_firstMoment (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 < β) (ht : 0 < t) (hR : 0 < R)
    (hc : 0 < c) (hι : 0 < ι) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hq : q.1 ∈ Icc (t/2) (3*t/4)) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) {J : ℝ} (hm : Integrable (fun ω => M (N ω)) P ∧ (∫ ω, |M (N ω)| ∂P) ≤ J)
    (hK₀ : 0 < K₀) (hlarge : 1 ≤ K₀/β) (hband : K₀ ≤ R ^ ι) (hub : R ^ ι / β ≤ b)
    (hK : 0 < K)
    (hpath : ∀ᵐ ω ∂P, ENNReal.ofReal C * (∫⁻ z, if G z (N ω) then W z else 0 ∂N ω) ≤
      ENNReal.ofReal (Y ω))
    (hbad : ∀ᵐ z ∂intensity d α, W z ≠ 0 → P.real {ω | ¬ G z (N ω)} ≤ e)
    (hbudget : e + 2 * J / K +
      2 * (R ^ (-(d : ℝ)/α) * (R ^ ι / β)) / K ≤ 1/2) :
    let E := ∫ ω in {ω | |M (N ω)| ≤ K}, Y ω ∂P
    let c₂ := C / 2 * (t/8) * 2 ^ d * α * (ι/2)
    C / 2 * (t/8) * 2 ^ d * (α * β ^ α * (ι * log R - log K₀)) ≤ E ∧
      0 < c₂ ∧ (exp (2 * log K₀ / ι) ≤ R → c₂ * (β ^ α * log R) ≤ E) := by
  obtain ⟨hs₁,hs₂⟩ := hq
  have hs : 0 ≤ q.1 := by linarith
  have hst : q.1 ≤ t := by linarith
  have hmadd : Measurable fun v : Atom (Fin d → ℝ) × Ω => M (N v.2 + Measure.dirac v.1) := by
    simpa only [insertKernel, add_apply, Kernel.comap_apply, Kernel.deterministic_apply] using
      measurable_compensatedM (N := insertKernel N) (α := α) (β := β) (a := a) (b := b)
        (R := R) (t := t) (s := q.1)
  apply retained_mecke_expectation_lower hN M measurable_compensatedM hmadd hα hβ ht hR hc hι
    ha (ha1.trans hb) hs hp hp2 hpd hK₀ hlarge hband hK hpath hm.1.abs hm.2 _ hbudget
  filter_upwards [hbad, compensatedM_add_one hN hα hβ ha (ha1.trans hb) hR hs hst] with z hbad hadd
  intro hw
  have hr : z.1 ∈ Icc (t/8) (t/4) := by
    by_contra h
    exact hw (by simp [retainedWeight, indicator_of_notMem h])
  have hz : z.2.2 ∈ Ioc (K₀ / β) (R ^ ι / β) := by
    by_contra h
    exact hw (by simp [retainedWeight, weight, indicator_of_notMem h,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans hα)])
  obtain ⟨_,hpos,hi,_,hmean⟩ := hadd (by linarith [hr.1]) (by linarith [hr.2])
    ⟨(ha1.trans hlarge).trans_lt hz.1, hz.2.trans hub⟩
  exact ⟨hbad hw,hi,hpos,hmean.trans (mul_le_mul_of_nonneg_left hz.2 (Real.rpow_nonneg hR.le _))⟩

/-- Unit-budget specialization of the retained Mecke estimate. -/
theorem retained_compensatedM_lower (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) (hR : 0 < R)
    (hc : 0 < c) (hι : 0 < ι) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hq : q.1 ∈ Icc (t/2) (3*t/4)) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) (hlog : α * β ^ α * log b ≤ 1)
    (hK₀ : 0 < K₀) (hlarge : 1 ≤ K₀/β) (hband : K₀ ≤ R ^ ι) (hub : R ^ ι / β ≤ b)
    (hK : 0 < K)
    (hpath : ∀ᵐ ω ∂P, ENNReal.ofReal C * (∫⁻ z, if G z (N ω) then W z else 0 ∂N ω) ≤
      ENNReal.ofReal (Y ω))
    (hbad : ∀ᵐ z ∂intensity d α, W z ≠ 0 → P.real {ω | ¬ G z (N ω)} ≤ e)
    (hbudget : e + 2 * firstMomentBound d α p t / K +
      2 * (R ^ (-(d : ℝ)/α) * (R ^ ι / β)) / K ≤ 1/2) :
    let E := ∫ ω in {ω | |M (N ω)| ≤ K}, Y ω ∂P
    let c₂ := C / 2 * (t/8) * 2 ^ d * α * (ι/2)
    C / 2 * (t/8) * 2 ^ d * (α * β ^ α * (ι * log R - log K₀)) ≤ E ∧
      0 < c₂ ∧ (exp (2 * log K₀ / ι) ≤ R → c₂ * (β ^ α * log R) ≤ E) := by
  have hm := compensatedM_uniform_L1 hN hα hβ hβ1 ha ha1 hb hR (show 0≤q.1 by linarith [hq.1])
    (show q.1≤t by linarith [hq.2]) hp hp2 hpd hlog
  exact retained_compensatedM_lower_of_firstMoment hN hα hβ ht hR hc hι ha ha1 hb hq hp hp2 hpd hm
    hK₀ hlarge hband hub hK hpath hbad hbudget

/-- At the manuscript cutoff, a uniform first absolute moment bound J yields the
retained window K = max 16 (16 J) for every admissible radius. -/
theorem retained_compensatedM_manuscript_of_firstMoment (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) (hR : 1 ≤ R)
    (hc : 0 < c) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : b = R ^ ((d:ℝ)/α + 1/(α-1))) (hbranch : R ^ (-(3/(4*α))) ≤ β)
    (hq : q.1 ∈ Icc (t/2) (3*t/4)) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) {J : ℝ} (hfirst : Integrable (fun ω => M (N ω)) P ∧ (∫ ω, |M (N ω)| ∂P) ≤ J)
    (hK₀ : 1 ≤ K₀) (hband : K₀ ≤ R ^ (1/(8*α)))
    (hpath : ∀ᵐ ω ∂P, ENNReal.ofReal C *
      (∫⁻ z, if G z (N ω) then retainedWeight α β t (K₀/β) (R^(1/(8*α))/β) q.2 z else 0 ∂N ω) ≤
        ENNReal.ofReal (Y ω))
    (hbad : ∀ᵐ z ∂intensity d α, retainedWeight α β t (K₀/β) (R^(1/(8*α))/β) q.2 z ≠ 0 →
      P.real {ω | ¬ G z (N ω)} ≤ 1/4) :
    let K := max 16 (16 * J)
    let ι := 1/(8*α)
    let c₂ := C / 2 * (t/8) * 2 ^ d * α * (ι/2)
    let E := ∫ ω in {ω | |M (N ω)| ≤ K}, Y ω ∂P
    1 ≤ K ∧ 0 < c₂ ∧ (exp (2 * log K₀ / ι) ≤ R → c₂ * (β ^ α * log R) ≤ E) := by
  let K := max 16 (16 * J)
  have hK16 : 16 ≤ K := le_max_left _ _
  have hKm : 16 * J ≤ K := le_max_right _ _
  have hK : 0 < K := by linarith
  have hα0 := zero_lt_one.trans hα
  have hR0 := zero_lt_one.trans_le hR
  have hι : 0 < 1/(8*α) := by positivity
  have hscale := retained_mark_scale hd hR hα0 hbranch
  have hδ := hscale.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hι.le))
  have hfit : R ^ (7/(8*α)) ≤ b := by
    rw [hb]
    apply Real.rpow_le_rpow_of_exponent_le hR
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hsmall : 7/(8*α) ≤ (d:ℝ)/α := by
      field_simp [hα0.ne']; linarith
    exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  have hb1 : 1 ≤ b := by
    apply le_trans _ hfit
    exact Real.one_le_rpow hR (by positivity)
  have hm : 2 * J / K ≤ 1/8 := (div_le_iff₀ hK).mpr (by linarith)
  have hcost : 2 * (R ^ (-(d:ℝ)/α) * (R^(1/(8*α))/β)) / K ≤ 1/8 :=
    (div_le_iff₀ hK).mpr (by linarith)
  have H := retained_compensatedM_lower_of_firstMoment hN hα hβ ht hR0 hc hι ha ha1 hb1 hq hp hp2 hpd hfirst
    (zero_lt_one.trans_le hK₀) ((one_le_div hβ).mpr (hβ1.trans hK₀)) hband (hscale.1.trans hfit) hK
    hpath hbad (by linarith)
  exact ⟨by change 1 ≤ K; linarith, H.2⟩

/-- Unit-budget specialization at the manuscript cutoff. -/
theorem retained_compensatedM_manuscript (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) (hR : 1 ≤ R)
    (hc : 0 < c) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : b = R ^ ((d:ℝ)/α + 1/(α-1))) (hbranch : R ^ (-(3/(4*α))) ≤ β)
    (hq : q.1 ∈ Icc (t/2) (3*t/4)) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p-1)/2 < 1) (hlog : α * β ^ α * log b ≤ 1)
    (hK₀ : 1 ≤ K₀) (hband : K₀ ≤ R ^ (1/(8*α)))
    (hpath : ∀ᵐ ω ∂P, ENNReal.ofReal C *
      (∫⁻ z, if G z (N ω) then retainedWeight α β t (K₀/β) (R^(1/(8*α))/β) q.2 z else 0 ∂N ω) ≤
        ENNReal.ofReal (Y ω))
    (hbad : ∀ᵐ z ∂intensity d α, retainedWeight α β t (K₀/β) (R^(1/(8*α))/β) q.2 z ≠ 0 →
      P.real {ω | ¬ G z (N ω)} ≤ 1/4) :
    let K := max 16 (16 * firstMomentBound d α p t)
    let ι := 1/(8*α)
    let c₂ := C / 2 * (t/8) * 2 ^ d * α * (ι/2)
    let E := ∫ ω in {ω | |M (N ω)| ≤ K}, Y ω ∂P
    1 ≤ K ∧ 0 < c₂ ∧ (exp (2 * log K₀ / ι) ≤ R → c₂ * (β ^ α * log R) ≤ E) := by
  have hb1 : 1≤b := by rw [hb]; apply Real.one_le_rpow hR; positivity [zero_lt_one.trans hα,sub_pos.mpr hα]
  have hm := compensatedM_uniform_L1 hN hα hβ hβ1 ha ha1 hb1 (zero_lt_one.trans_le hR) (show 0≤q.1 by linarith [hq.1])
    (show q.1≤t by linarith [hq.2]) hp hp2 hpd hlog
  exact retained_compensatedM_manuscript_of_firstMoment hN hd hα hβ hβ1 ht hR hc ha ha1 hb hbranch hq hp hp2 hpd
    hm hK₀ hband hpath hbad

end Retained
end StablePAM.SectionFour
