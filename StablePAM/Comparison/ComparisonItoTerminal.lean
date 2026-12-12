import StablePAM.Comparison.ComparisonItoTimeLimit

/-! Terminal-time passage for bounded-gradient cutoff comparison tests. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
namespace StablePAM.SectionFour

/-- A test on [0,t) admitting compact-strip Itô data and a Lipschitz terminal trace. -/
structure WindowItoFamily (t : ℝ) where
  v : ℝ → ℝ → ℝ
  vx : ℝ → ℝ → ℝ
  vs : ℝ → ℝ → ℝ
  f : ℝ → ℝ
  meas_v : Measurable (uncurry v)
  meas_vx : Measurable (uncurry vx)
  meas_vs : Measurable (uncurry vs)
  strip : ∀ T ∈ Ioo 0 t, ∃ V : WindowItoTest T, V.v = v ∧ V.vx = vx ∧ V.vs = vs
  lip_f : LipschitzWith 1 f
  lip_v : ∀ s ∈ Ioo 0 t, LipschitzWith 1 (v s)
  trace_bound : ∃ e : ℝ → ℝ, Tendsto e (𝓝[<] t) (𝓝 0) ∧ ∀ s ∈ Ioo 0 t, ∀ x, ‖v s x - f x‖ ≤ e s
  time_bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 t) ∧ ∀ s ∈ Ioo 0 t, ∀ x, ‖vs s x‖ ≤ g s

namespace WindowItoFamily
variable {t : ℝ} (W : WindowItoFamily t)

noncomputable def increment (s x u : ℝ) := W.v s (x+u) - W.v s x - W.vx s x * u

theorem measurable_increment : Measurable fun v : ℝ × ℝ × ℝ => W.increment v.1 v.2.1 v.2.2 :=
  ((W.meas_v.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).add
    (measurable_snd.comp measurable_snd)))).sub (W.meas_v.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).sub
    ((W.meas_vx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_snd.comp measurable_snd))

theorem deriv_x {s : ℝ} (hs : s ∈ Ioo 0 t) (x : ℝ) : HasDerivAt (W.v s) (W.vx s x) x := by
  obtain ⟨V,hv,hx,_⟩ := W.strip s hs
  simpa only [hv,hx] using V.deriv_x s ⟨hs.1.le,le_rfl⟩ x

theorem increment_eq_remainder {s : ℝ} (hs : s ∈ Ioo 0 t) (x u : ℝ) :
    W.increment s x u = jumpRemainder (W.v s) x u := by
  simp only [increment,jumpRemainder,(W.deriv_x hs x).deriv,mul_comm]

theorem norm_increment {s : ℝ} (hs : s ∈ Ioo 0 t) (x u : ℝ) :
    ‖W.increment s x u‖ ≤ 2 * ‖u‖ := by
  have h := W.lip_v s hs
  have he : ‖W.v s (x+u) - W.v s x‖ ≤ ‖u‖ := by simpa [dist_eq_norm] using h.dist_le_mul (x+u) x
  have hd : ‖W.vx s x‖ ≤ 1 := (W.deriv_x hs x).deriv ▸ norm_deriv_le_of_lipschitz h
  calc
    _ ≤ ‖W.v s (x+u) - W.v s x‖ + ‖W.vx s x * u‖ := norm_sub_le .. 
    _ ≤ ‖u‖ + 1 * ‖u‖ := by rw [norm_mul]; gcongr
    _ = _ := by ring

end WindowItoFamily

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

private theorem endpoint_test_tendsto (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (W : WindowItoFamily t) :
    Tendsto (fun s => ∫ ω, W.v s (compensatedM α β a b R t s (N ω)) ∂P) (𝓝[<] t)
      (𝓝 (∫ ω, W.f (compensatedM α β a b R t t (N ω)) ∂P)) := by
  let X := fun s ω => compensatedM α β a b R t s (N ω)
  let j := fun ω => windowJump α β a b R t (N ω)
  let B := fun ω => (∫ z, ‖j ω z‖ ∂N ω) + ∫ z, ‖j ω z‖ ∂intensity d α
  have hE := windowJump_envelopes (R := R) hN hα hβ ha hab ht.le
  obtain ⟨e,he,hflat⟩ := W.trace_bound
  have hg : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),self_mem_nhdsWithin (s := Iio t)] with s hs hst
    exact ⟨hs,hst⟩
  have hX : ∀ s, Measurable (X s) := fun _ => measurable_compensatedM
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => 1 + (‖W.f 0‖ + B ω))
  · exact Eventually.of_forall fun s => (W.meas_v.comp (measurable_const.prodMk (hX s))).aestronglyMeasurable
  · filter_upwards [hg,he.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs he'
    filter_upwards [hE.2.2] with ω hω
    have hb : ‖X s ω‖ ≤ B ω := by simpa only [min_eq_left hs.2.le] using hω s
    have hfx : ‖W.f (X s ω) - W.f 0‖ ≤ ‖X s ω‖ := by
      simpa [dist_eq_norm] using W.lip_f.dist_le_mul (X s ω) 0
    have h1 := norm_sub_le (W.v s (X s ω) - W.f (X s ω)) (-W.f (X s ω))
    have h2 := norm_sub_le (W.f (X s ω) - W.f 0) (-W.f 0)
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at h1 h2
    linarith [hflat s hs (X s ω),show e s < 1 from he']
  · exact (integrable_const _).add ((integrable_const _).add hE.2.1)
  · filter_upwards [ae_compensatedM_terminal_left (R := R) hN hα hβ ha hab ht.le] with ω hω
    have htrace : Tendsto (fun s => W.v s (X s ω)-W.f (X s ω)) (𝓝[<] t) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hg.mono fun s hs => hflat s hs _) he
    simpa only [X,comp_apply,zero_add,sub_add_cancel] using htrace.add (W.lip_f.continuous.continuousAt.tendsto.comp hω)

/-- Terminal expected comparison before splitting the three mark ranges. Both signed integrands
are integrable on the full product spaces. The endpoint uses only finite-band first moments. -/
theorem compensatedM_ito_terminal (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (W : WindowItoFamily t) :
    let X := fun s ω => compensatedM α β a b R t s (N ω)
    let j := fun ω => windowJump α β a b R t (N ω)
    let F := fun ω s => W.vs s (X s ω)
    let H := fun ω (p : WindowAtom d) => W.increment p.1 (X p.1 ω) (j ω p)
    Integrable (uncurry F) (P.prod (volume.restrict (Ioo 0 t))) ∧
    Integrable (uncurry H) (P.prod ((intensity d α).restrict (Prod.fst ⁻¹' Ioo 0 t))) ∧
    (∫ ω, W.f (X t ω) ∂P) - W.v 0 0 =
      (∫ ω, ∫ s in Ioo 0 t, F ω s ∂volume ∂P) +
      (∫ ω, ∫ p in Prod.fst ⁻¹' Ioo 0 t, H ω p ∂intensity d α ∂P) := by
  let X := fun s ω => compensatedM α β a b R t s (N ω)
  let j := fun ω => windowJump α β a b R t (N ω)
  let F := fun ω s => W.vs s (X s ω)
  let H := fun ω (p : WindowAtom d) => W.increment p.1 (X p.1 ω) (j ω p)
  have hXm : Measurable (uncurry X) := measurable_compensatedM_time
  have hFm : Measurable (uncurry F) := W.meas_vs.comp (measurable_snd.prodMk (hXm.comp measurable_swap))
  have hHm : Measurable (uncurry H) := W.measurable_increment.comp
    ((measurable_fst.comp measurable_snd).prodMk ((hXm.comp
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk measurable_windowJump))
  obtain ⟨g,hg,hgB⟩ := W.time_bound
  have hset : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have iF : Integrable (uncurry F) (P.prod (volume.restrict (Ioo 0 t))) := by
    apply (hg.comp_snd P).mono' hFm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae hset] with u hu
    exact hgB _ hu _
  let S := (Prod.fst : WindowAtom d → ℝ) ⁻¹' Ioo 0 t
  have ip := (windowJump_envelopes (R := R) hN hα hβ ha hab ht.le).1
  have ip' : Integrable (uncurry j) (P.prod ((intensity d α).restrict S)) :=
    ip.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hs' : ∀ᵐ p ∂(intensity d α).restrict S, p ∈ S := ae_restrict_mem (measurable_fst measurableSet_Ioo)
  have iH : Integrable (uncurry H) (P.prod ((intensity d α).restrict S)) := by
    apply (ip'.norm.const_mul 2).mono' hHm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae hs'] with u hu
    exact W.norm_increment hu _ _
  refine ⟨iF,iH,?_⟩
  have h1 := nested_time_slab_tendsto (τ := id) measurable_id iF
  have h2 := nested_time_slab_tendsto (τ := (Prod.fst : WindowAtom d → ℝ)) measurable_fst iH
  have hl := (endpoint_test_tendsto (R := R) hN hα hβ ha hab ht W).sub_const (W.v 0 0)
  apply tendsto_nhds_unique hl
  apply (h1.add h2).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),self_mem_nhdsWithin (s := Iio t)] with s hs hst
  obtain ⟨V,hv,hx,ht'⟩ := W.strip s ⟨hs,hst⟩
  have he := (compensatedM_ito_mean (R := R) hN hα hβ ha hab hs (show s ≤ t from le_of_lt hst) V).2
  rw [hv,ht'] at he
  rw [he]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  dsimp only
  rw [← integral_indicator (measurable_fst measurableSet_Ioc)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hc : z.1 ∈ Ioc 0 s
  · simp only [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc 0 s from hc),WindowItoTest.correction,ite_eq_left hc,
      F,H,WindowItoFamily.increment,hv,hx]
    rfl
  · simp only [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc 0 s from hc),WindowItoTest.correction,ite_eq_right hc]

end StablePAM.SectionFour
