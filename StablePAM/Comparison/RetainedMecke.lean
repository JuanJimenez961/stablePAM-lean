import StablePAM.Comparison.RetainedMarks
import StablePAM.Moments.Medium

/-! The retained-atom Mecke step in the lower bound in Section 4. -/

open MeasureTheory ProbabilityTheory Set Real ENNReal
open scoped Classical

namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]


/-- An atom of zero weight leaves every term of the cutoff series unchanged. -/
private theorem sol_add_zero_mark {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (r : ℝ) (g : ℝ × X → ℝ≥0∞)
    (c : ℝ) (m : Measure (Atom X)) (p : Atom X) (hz : w p.2.2 = 0) (q : ℝ × X) :
    sol ρ w r g c (m + Measure.dirac p) q = sol ρ w r g c m q := by
  have h (n : ℕ) : ∀ q', chain ρ w r g (m + Measure.dirac p) n q' = chain ρ w r g m n q' := by
    induction n with
    | zero => intro q'; rfl
    | succ n ih =>
      intro q'
      simp only [chain, lintegral_add_measure, lintegral_dirac, ih]
      simp [link, hz]
  simp only [sol, h]

/-- The two small-mark coefficient tests defining G, with q = (s,y) and p = (r,w,z). -/
def retainedGood (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (p : Atom (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) : Prop :=
  1 / 2 ≤ cutoffSol α β a 1 m (p.1, p.2.1) ∧
    heat (q.1 - p.1) q.2 p.2.1 / 2 ≤ cutoffKernel α β a 1 m p.1 p.2.1 q

theorem retainedGood_insert_at {α β a : ℝ} {q : ℝ × (Fin d → ℝ)} (p z : Atom (Fin d → ℝ))
    (hz : 1 < z.2.2) (m : Measure (Atom (Fin d → ℝ))) :
    retainedGood α β a q p (m + Measure.dirac z) ↔ retainedGood α β a q p m := by
  have hw : weight β a 1 z.2.2 = 0 := indicator_of_notMem (show z.2.2 ∉ Ioc a 1 from fun h => hz.not_ge h.2) _
  unfold retainedGood cutoffSol cutoffKernel
  simp only [sol_add_zero_mark _ _ _ _ _ m z hw]

theorem retainedGood_insert {α β a : ℝ} {q : ℝ × (Fin d → ℝ)} (p : Atom (Fin d → ℝ))
    (hz : 1 < p.2.2) (m : Measure (Atom (Fin d → ℝ))) :
    retainedGood α β a q p (m + Measure.dirac p) ↔ retainedGood α β a q p m :=
  retainedGood_insert_at p p hz m

theorem measurable_good {T : Type*} [MeasurableSpace T] (N : Kernel T (Atom (Fin d → ℝ)))
    [IsSFiniteKernel N] (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (pt : T → (Atom (Fin d → ℝ))) (hp : Measurable pt) :
    MeasurableSet {v | retainedGood α β a q (pt v) (N v)} := by
  let start := fun v => ((pt v).1, (pt v).2.1)
  have hstart : Measurable start :=
    (measurable_fst.comp hp).prodMk (measurable_fst.comp (measurable_snd.comp hp))
  have hflat := (measurable_cutoffSol (d := d) (α := α) (β := β) (a := a) (b := 1) (N := N)).comp
    (hstart.prodMk measurable_id : Measurable (fun v : T => (start v, v)))
  have hkernel := (measurable_solK_kernel heat (weight β a 1) measurable_heat
    (measurable_weight β a 1) (mass α β a 1) N).comp
    ((hstart.prodMk (measurable_const (a := q))).prodMk measurable_id :
      Measurable (fun v : T => ((start v, q), v)))
  have hρ := (measurable_heat (d := d)).comp (show Measurable
    (fun v : T => (q.1 - (pt v).1, q.2, (pt v).2.1)) by fun_prop)
  have hg := (measurableSet_le (measurable_const (a := (1/2 : ℝ≥0∞))) hflat).inter
    (measurableSet_le (hρ.div_const 2) hkernel)
  have hprof (r : ℝ) (w : Fin d → ℝ) : kprof heat r w = fun v => heat (v.1-r) v.2 w := rfl
  simpa only [retainedGood, cutoffKernel, solK, hprof, start, Function.comp_def,
    Set.ofPred_and, Pi.div_def] using hg

/-- Nonnegative mark weight on the time interval and translated spatial cube of the proof. -/
noncomputable def retainedWeight (α β t L U : ℝ) (y : Fin d → ℝ) (p : Atom (Fin d → ℝ)) : ℝ≥0∞ :=
  (Icc (t/8) (t/4)).indicator (fun _ => 1) p.1 *
    ((Icc (fun i => y i - 1) (fun i => y i + 1)).indicator (fun _ => 1) p.2.1 *
      weight β L U p.2.2 ^ α)

theorem measurable_retainedWeight (α β t L U : ℝ) (y : Fin d → ℝ) :
    Measurable (retainedWeight α β t L U y) :=
  ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
    (((measurable_const.indicator measurableSet_Icc).comp (measurable_fst.comp measurable_snd)).mul
      (((measurable_weight β L U).pow_const α).comp (measurable_snd.comp measurable_snd)))

/-- The intensity of the weighted retained region includes both the time length and cube volume. -/
theorem retainedWeight_intensity {α β t R ι K₀ : ℝ} (y : Fin d → ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hR : 0 < R) (hK₀ : 0 < K₀) (hband : K₀ ≤ R ^ ι) :
    ∫⁻ p, retainedWeight α β t (K₀ / β) (R ^ ι / β) y p ∂intensity d α =
      ENNReal.ofReal (t / 8) * 2 ^ d * ENNReal.ofReal (α * β ^ α * (ι * log R - log K₀)) := by
  let T := (Icc (t/8) (t/4)).indicator (fun _ => (1 : ℝ≥0∞))
  let V := (Icc (fun i => y i - 1) (fun i => y i + 1)).indicator (fun _ => (1 : ℝ≥0∞))
  let Z := fun z => weight β (K₀ / β) (R ^ ι / β) z ^ α
  have hT : Measurable T := measurable_const.indicator measurableSet_Icc
  have hV : Measurable V := measurable_const.indicator measurableSet_Icc
  have hZ : Measurable Z := (measurable_weight _ _ _).pow_const α
  change (∫⁻ p : (Atom (Fin d → ℝ)), T p.1 * (V p.2.1 * Z p.2.2) ∂volume.prod (volume.prod (levyMeasure α))) = _
  rw [lintegral_prod_mul (f := T) (g := fun p : (Fin d → ℝ) × ℝ => V p.1 * Z p.2) hT.aemeasurable
      ((hV.comp measurable_fst).mul (hZ.comp measurable_snd)).aemeasurable,
    lintegral_prod_mul hV.aemeasurable hZ.aemeasurable]
  unfold T V Z
  rw [lintegral_indicator_const measurableSet_Icc, lintegral_indicator_const measurableSet_Icc,
    retained_mark_log_integral hα hβ hR hK₀ hband, Real.volume_Icc, Real.volume_Icc_pi]
  simp [show t/4 - t/8 = t/8 by ring, show ∀ i, (y i + 1) - (y i - 1) = 2 by intro i; ring,
    mul_assoc]

/-- Markov's inequality for the original observable and its add-one increment, combined with
the failure probability of G. No independence between the three tests is required. -/
theorem retained_insert_probability {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Set Ω) (M D : Ω → ℝ) {K e m δ : ℝ} (hK : 0 < K)
    (hG : MeasurableSet G) (hM : Measurable M) (hD : Measurable D)
    (hbad : P.real Gᶜ ≤ e) (hMi : Integrable (fun ω => |M ω|) P)
    (hDi : Integrable D P) (hDpos : 0 ≤ᵐ[P] D)
    (hm : ∫ ω, |M ω| ∂P ≤ m) (hd : ∫ ω, D ω ∂P ≤ δ) :
    1 - e - 2*m/K - 2*δ/K ≤ P.real (G ∩ {ω | |M ω + D ω| ≤ K}) := by
  let B := {ω | K/2 ≤ |M ω|}
  let C := {ω | K/2 ≤ D ω}
  let H := G ∩ {ω | |M ω + D ω| ≤ K}
  have hH : MeasurableSet H := hG.inter (measurableSet_le (continuous_abs.measurable.comp (hM.add hD)) measurable_const)
  have hsub : Hᶜ ≤ᵐ[P] Gᶜ ∪ B ∪ C := by
    filter_upwards [hDpos] with ω hpos
    intro hnot
    by_contra h
    have hg : ω ∈ G := by by_contra hn; exact h (Or.inl (Or.inl hn))
    have hb : ω ∉ B := fun hb => h (Or.inl (Or.inr hb))
    have hc : ω ∉ C := fun hc => h (Or.inr hc)
    change ¬ K/2 ≤ |M ω| at hb
    change ¬ K/2 ≤ D ω at hc
    have hbound : |M ω + D ω| ≤ K := (abs_add_le (M ω) (D ω)).trans (by
      rw [abs_of_nonneg hpos]; linarith)
    exact hnot ⟨hg, hbound⟩
  have hprob := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  change P.real Hᶜ ≤ P.real (Gᶜ ∪ B ∪ C) at hprob
  rw [probReal_compl_eq_one_sub hH] at hprob
  have hb := (mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => |M ω|)
    (ae_of_all _ fun _ => abs_nonneg _) hMi (K/2)).trans hm
  have hc := (mul_meas_ge_le_integral_of_nonneg hDpos hDi (K/2)).trans hd
  have hB : P.real B ≤ 2*m/K := (le_div_iff₀ hK).mpr (by change _ * K ≤ _; dsimp [B]; linarith)
  have hC : P.real C ≤ 2*δ/K := (le_div_iff₀ hK).mpr (by dsimp [C]; linarith)
  change _ ≤ P.real H
  linarith [measureReal_union_le (μ := P) (Gᶜ ∪ B) C, measureReal_union_le (μ := P) Gᶜ B]

private theorem markPsi_nonneg_of_nonneg {α u : ℝ} (hα : 1 ≤ α) (hu : 0 ≤ u) :
    0 ≤ markPsi α u := by
  have h := one_add_mul_self_le_rpow_one_add (s := u - 1) (by linarith) hα
  rw [show 1 + (u - 1) = u by ring] at h
  unfold markPsi
  linarith

/-- The cutoff moment theorem makes the truncated expectation a finite real integral. -/
theorem integrable_markPsi_cutoff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β a b p : ℝ} (q : ℝ × (Fin d → ℝ)) (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p - 1) / 2 < 1) (hq : 0 ≤ q.1) :
    Integrable (fun ω => markPsi α (cutoffSol α β a b (N ω) q).toReal) P := by
  let u := fun ω => cutoffSol α β a b (N ω) q
  have huf := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q, ω)))
  have hu : Measurable u := by simpa only [u, Function.comp_def] using huf
  have hm : (∫⁻ ω, u ω ^ p ∂P) ≤ _ := lintegral_cutoffSol_rpow_le hN hα hβ ha hab hp hp2 hpd hq q.2
  have hi : Integrable (fun ω => (u ω).toReal ^ p) P := by
    simp only [ENNReal.toReal_rpow]
    exact integrable_toReal_of_lintegral_ne_top (hu.pow_const p).aemeasurable
      (lt_of_le_of_lt hm ENNReal.ofReal_lt_top).ne
  apply ((integrable_const (1 + α)).add hi).mono'
  · unfold markPsi
    exact (((hu.ennreal_toReal.pow_const α).sub measurable_const).sub
      (measurable_const.mul (hu.ennreal_toReal.sub measurable_const))).aestronglyMeasurable
  · filter_upwards with ω
    let x := (u ω).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    change ‖markPsi α x‖ ≤ 1 + α + x ^ p
    rw [Real.norm_eq_abs, abs_of_nonneg (markPsi_nonneg_of_nonneg hα.le hx)]
    unfold markPsi
    have hax := mul_nonneg (zero_lt_one.trans hα).le hx
    rcases le_total x 1 with hx1 | hx1
    · linarith [Real.rpow_le_one hx hx1 (zero_lt_one.trans hα).le, Real.rpow_nonneg hx p]
    · linarith [Real.rpow_le_rpow_of_exponent_le hx1 hp.le]

section LowerBound

variable {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α β a b t R ι K₀ K c e m δ : ℝ} {q : ℝ × (Fin d → ℝ)}

local notation "W" => retainedWeight α β t (K₀ / β) (R ^ ι / β) (Prod.snd q)
local notation "G" => retainedGood α β a q
local notation "C" => markPsi α 2 / 2 ^ α * c ^ α
local notation "Y" => fun ω => markPsi α (ENNReal.toReal (cutoffSol α β a b (N ω) q))

/-- The probabilistic step following (4.26). The inputs are the pathwise retained-sum bound,
the failure probability for the two small-mark coefficients, and the original and add-one
first moments. Their error budget yields the factor 1/2 under the Mecke integral. -/
theorem retained_mecke_expectation_lower (hN : SatisfiesMecke N P (intensity d α))
    (M : Measure (Atom (Fin d → ℝ)) → ℝ) (hM : Measurable (fun ω => M (N ω)))
    (hMadd : Measurable (fun v : (Atom (Fin d → ℝ)) × Ω => M (N v.2 + Measure.dirac v.1)))
    (hα : 1 < α) (hβ : 0 < β) (ht : 0 < t) (hR : 0 < R) (hc : 0 < c) (hι : 0 < ι)
    (ha : 0 < a) (hab : a ≤ b) (hq : 0 ≤ q.1) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p - 1) / 2 < 1)
    (hK₀ : 0 < K₀) (hlarge : 1 ≤ K₀ / β) (hband : K₀ ≤ R ^ ι) (hK : 0 < K)
    (hpath : ∀ᵐ ω ∂P, ENNReal.ofReal C * (∫⁻ p, if G p (N ω) then W p else 0 ∂N ω) ≤
      ENNReal.ofReal (Y ω))
    (hMi : Integrable (fun ω => |M (N ω)|) P) (hm : ∫ ω, |M (N ω)| ∂P ≤ m)
    (hlocal : ∀ᵐ p ∂intensity d α, W p ≠ 0 →
      P.real {ω | ¬ G p (N ω)} ≤ e ∧
      Integrable (fun ω => M (N ω + Measure.dirac p) - M (N ω)) P ∧
      (∀ᵐ ω ∂P, 0 ≤ M (N ω + Measure.dirac p) - M (N ω)) ∧
      (∫ ω, M (N ω + Measure.dirac p) - M (N ω) ∂P) ≤ δ)
    (hbudget : e + 2*m/K + 2*δ/K ≤ 1/2) :
    let expectation := ∫ ω in {ω | |M (N ω)| ≤ K}, Y ω ∂P
    let c₂ := C / 2 * (t/8) * 2 ^ d * α * (ι/2)
    C / 2 * (t/8) * 2 ^ d * (α * β ^ α * (ι * log R - log K₀)) ≤ expectation ∧
      0 < c₂ ∧ (exp (2 * log K₀ / ι) ≤ R → c₂ * (β ^ α * log R) ≤ expectation) := by
  have hYi := (integrable_markPsi_cutoff q hN hα hβ.le ha hab hp hp2 hpd hq).integrableOn
    (s := {ω | |M (N ω)| ≤ K})
  let E := {ω | |M (N ω)| ≤ K}
  have hE : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp hM) measurable_const
  let F := fun (p : Atom (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) => if G p n ∧ |M n| ≤ K then W p else 0
  let base : Kernel ((Atom (Fin d → ℝ)) × Ω) (Atom (Fin d → ℝ)) := N.comap (fun v : (Atom (Fin d → ℝ)) × Ω => v.2) measurable_snd
  let added : Kernel ((Atom (Fin d → ℝ)) × Ω) (Atom (Fin d → ℝ)) := base + Kernel.deterministic Prod.fst measurable_fst
  let _ : IsSFiniteKernel base := by dsimp [base]; infer_instance
  let _ : IsSFiniteKernel added := by dsimp [added]; infer_instance
  have hpre : MeasurableSet {v : (Atom (Fin d → ℝ)) × Ω | G v.1 (N v.2)} :=
    measurable_good base α β a q Prod.fst measurable_fst
  have hpost : MeasurableSet {v : (Atom (Fin d → ℝ)) × Ω | G v.1 (N v.2 + Measure.dirac v.1)} := by
    simpa only [added, base, add_apply, Kernel.comap_apply, Kernel.deterministic_apply]
      using measurable_good added α β a q Prod.fst measurable_fst
  have hW := measurable_retainedWeight α β t (K₀ / β) (R ^ ι / β) q.2
  have heq := hN.mecke F (Measurable.ite (hpre.inter (measurableSet_le
      (continuous_abs.measurable.comp (hM.comp measurable_snd)) measurable_const))
      (hW.comp measurable_fst) measurable_const)
    (Measurable.ite (hpost.inter (measurableSet_le
      (continuous_abs.measurable.comp hMadd) measurable_const))
      (hW.comp measurable_fst) measurable_const)
  have hprob : ∀ᵐ p ∂intensity d α, ENNReal.ofReal (1/2) * W p ≤
      ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P := by
    filter_upwards [hlocal] with p hp
    by_cases hw : W p = 0
    · simp [hw]
    have hz : 1 < p.2.2 := by
      by_contra hn
      have hout : p.2.2 ∉ Ioc (K₀ / β) (R ^ ι / β) := fun h => hn (hlarge.trans_lt h.1)
      exact hw (by simp [retainedWeight, weight, indicator_of_notMem hout, ENNReal.zero_rpow_of_pos
        (zero_lt_one.trans hα)])
    obtain ⟨hbad, hi, hpos, hmean⟩ := hp hw
    let D := fun ω => M (N ω + Measure.dirac p) - M (N ω)
    have hD : Measurable D := (hMadd.comp (measurable_const.prodMk measurable_id)).sub hM
    have hg : MeasurableSet {ω | G p (N ω)} := measurable_good N α β a q _ measurable_const
    have hacc := retained_insert_probability {ω | G p (N ω)} _ D hK hg hM hD hbad hMi hi hpos hm hmean
    let H := {ω | G p (N ω)} ∩ {ω | |M (N ω + Measure.dirac p)| ≤ K}
    have hprobH : 1/2 ≤ P.real H := by
      simpa only [D, show ∀ x z : ℝ, x + (z - x) = z by intros; ring] using
        (show 1/2 ≤ 1 - e - 2*m/K - 2*δ/K by linarith).trans hacc
    have hmH : MeasurableSet H := hg.inter (measurableSet_le
      (continuous_abs.measurable.comp (hMadd.comp (measurable_const.prodMk measurable_id))) measurable_const)
    have hF : (fun ω => F p (N ω + Measure.dirac p)) = H.indicator (fun _ => W p) := by
      funext ω
      simp only [F, H, indicator, mem_inter_iff, mem_ofPred_eq, retainedGood_insert p hz]
    rw [hF, lintegral_indicator_const hmH, mul_comm (W p)]
    exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal hprobH).trans_eq ofReal_measureReal) _
  have hweighted : ENNReal.ofReal C * (ENNReal.ofReal (1/2) * ∫⁻ p, W p ∂intensity d α) ≤
      ∫⁻ ω, E.indicator (fun v => ENNReal.ofReal (Y v)) ω ∂P := by
    rw [← lintegral_const_mul _ hW]
    apply le_trans (mul_le_mul_right (lintegral_mono_ae hprob) _)
    rw [← heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hpath] with ω hp
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      change |M (N ω)| ≤ K at h
      simpa only [F, h, and_true] using hp
    · rw [indicator_of_notMem h]
      change ¬ |M (N ω)| ≤ K at h
      simp [F, h]
  have hYpos (ω : Ω) : 0 ≤ Y ω := markPsi_nonneg_of_nonneg hα.le ENNReal.toReal_nonneg
  have hCpos : 0 < C := mul_pos (markPsi_constant_pos hα) (Real.rpow_pos_of_pos hc _)
  have hC := hCpos.le
  have hαpos := zero_lt_one.trans hα
  rw [lintegral_indicator hE, ← ofReal_integral_eq_lintegral_ofReal hYi (ae_of_all _ hYpos),
    retainedWeight_intensity _ (zero_lt_one.trans hα) hβ hR hK₀ hband] at hweighted
  have hexact : C / 2 * (t/8) * 2 ^ d * (α * β ^ α * (ι * log R - log K₀)) ≤
      ∫ ω in E, Y ω ∂P := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hYpos)).mp
    convert hweighted using 1
    rw [div_eq_mul_inv C, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC]
    simp [ENNReal.ofReal_pow, mul_assoc]
  refine ⟨hexact, by positivity, ?_⟩
  intro hRlarge
  have hlog := Real.log_le_log (exp_pos _) hRlarge
  rw [Real.log_exp, div_le_iff₀ hι] at hlog
  have hhalf : ι / 2 * log R ≤ ι * log R - log K₀ := by linarith [mul_comm (log R) ι]
  apply le_trans _ hexact
  calc
    _ = (C / 2 * (t/8) * 2 ^ d * (α * β ^ α)) * (ι / 2 * log R) := by ring
    _ ≤ _ := by rw [mul_assoc (C / 2 * (t/8) * 2 ^ d)]; gcongr

end LowerBound

end StablePAM
