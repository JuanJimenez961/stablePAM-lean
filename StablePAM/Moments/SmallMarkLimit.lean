import StablePAM.Moments.SmallMarkCauchy

/-! Lᵖ limits of the small-mark fields, with the same finite-cutoff error bound. -/
open MeasureTheory ProbabilityTheory ENNReal Set Filter
open scoped Topology
namespace StablePAM

private theorem limit_of_cutoff_bound {E : Type*} [PseudoEMetricSpace E] [CompleteSpace E]
    (F : ℝ → E) {e : ℝ → ℝ≥0∞} (he : Tendsto (fun n => e (invLevel n)) atTop (𝓝 0))
    (hb : ∀ a' ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioc (0:ℝ) 1, a' ≤ a → edist (F a') (F a) ≤ e a) :
    ∃ f : E, ∀ a ∈ Ioc (0:ℝ) 1, edist f (F a) ≤ e a := by
  have ham : Antitone invLevel := antitone_nat_of_succ_le invLevel_anti
  have hmem (n : ℕ) : invLevel n ∈ Ioc (0:ℝ) 1 := ⟨invLevel_pos n,(ham (Nat.zero_le n)).trans_eq (by norm_num [invLevel])⟩
  have hseq : CauchySeq (fun n => F (invLevel n)) := by
    apply EMetric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (he.eventually_lt_const hε).exists
    exact ⟨n,fun m hm => (hb _ (hmem m) _ (hmem n) (ham hm)).trans_lt hn⟩
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨f,fun a ha => le_of_tendsto_of_tendsto (hf.edist tendsto_const_nhds) tendsto_const_nhds ?_⟩
  filter_upwards [tendsto_invLevel.eventually_lt_const ha.1] with k hk using hb _ (hmem k) _ ha hk.le

lemma lpLimit_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p δ C : ℝ} (hp : 1 < p) (hd : 0 < δ) (F : ℝ → Ω → ℝ)
    (hmem : ∀ a ∈ Ioc (0:ℝ) 1, MemLp (F a) (ENNReal.ofReal p) P)
    (hb : ∀ a' ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioc (0:ℝ) 1, a' ≤ a →
      (∫⁻ ω, ‖F a' ω-F a ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal C * ENNReal.ofReal (a^δ)) :
    ∃ f : Lp ℝ (ENNReal.ofReal p) P, ∀ a ∈ Ioc (0:ℝ) 1,
      eLpNorm (fun ω => F a ω-f ω) (ENNReal.ofReal p) P ≤
        (ENNReal.ofReal C * ENNReal.ofReal (a^δ)) ^ (1/p) := by
  classical
  have hp0 := zero_lt_one.trans hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  let A := fun a => if h : a ∈ Ioc (0:ℝ) 1 then (hmem a h).toLp (F a) else 0
  let e := fun a : ℝ => (ENNReal.ofReal C * ENNReal.ofReal (a^δ))^(1/p)
  have hr := tendsto_invLevel.rpow_const (Or.inr hd.le)
  simp only [Real.zero_rpow hd.ne'] at hr
  have hr' := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hr) (Or.inr ENNReal.ofReal_ne_top :
      ENNReal.ofReal 0 ≠ 0 ∨ ENNReal.ofReal C ≠ ∞)
  simp only [ENNReal.ofReal_zero,mul_zero] at hr'
  have he : Tendsto (fun n => e (invLevel n)) atTop (𝓝 0) := by
    simpa only [e,Function.comp_def,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using
      (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp hr'
  have ha : ∀ a' ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioc (0:ℝ) 1, a' ≤ a → edist (A a') (A a) ≤ e a := by
    intro a' ha' a ha hle
    simp only [A,dite_eq_left ha',dite_eq_left ha,Lp.edist_toLp_toLp]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      ((hmem a' ha').aestronglyMeasurable.sub (hmem a ha).aestronglyMeasurable),
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (hb a' ha' a ha hle) (one_div_pos.mpr hp0).le
  obtain ⟨f,hf⟩ := limit_of_cutoff_bound A he ha
  refine ⟨f,?_⟩
  intro a h
  have h' := hf a h
  rw [edist_comm] at h'
  simp only [A,dite_eq_left h] at h'
  rw [Lp.edist_def] at h'
  apply le_trans _ h'
  exact (eLpNorm_congr_ae ((hmem a h).coeFn_toLp.symm.sub (Filter.EventuallyEq.rfl (f := (f : Ω → ℝ))))).le

lemma memLp_of_centered_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) {m p : ℝ} (hp : 0 < p)
    (hI : (∫⁻ ω, ‖F ω - m‖ₑ^p ∂P) ≠ ∞) : MemLp F (ENNReal.ofReal p) P := by
  have hm : MemLp (fun ω => F ω-m) (ENNReal.ofReal p) P := by
    have hmeas : AEStronglyMeasurable (fun ω => F ω-m) P := (hF.sub measurable_const).aestronglyMeasurable
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hmeas,ENNReal.toReal_ofReal hp.le]
    exact (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp).le hI).lt_top
  have he : ((fun ω => F ω-m) + fun _ => m) = F := funext fun ω => sub_add_cancel _ _
  exact he ▸ hm.add (memLp_const m)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β p l : ℝ}

/-- There is an Lᵖ kernel at zero lower cutoff at each fixed pair of endpoints.
The rate is uniform after division by the heat kernel on bounded time differences. -/
theorem exists_small_kernel_limit (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (v : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) :
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P, ∀ a ∈ Ioc (0:ℝ) 1,
      eLpNorm (fun ω => (cutoffKernel α β a 1 (N ω) l v q).toReal-Z ω) (ENNReal.ofReal p) P ≤
        ((ENNReal.ofReal (β^p) * heatMomentEnvelope l (smallMarkRate d α p) p (kprof heat l v) q) *
          ENNReal.ofReal (a^(p-α))) ^ (1/p) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  let B := ENNReal.ofReal (β^p) * heatMomentEnvelope l (smallMarkRate d α p) p (kprof heat l v) q
  have hW (rate : ℝ) : heatMomentEnvelope l rate p (kprof heat l v) q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW _)
  refine (lpLimit_of_moment (C := B.toReal) (hα.trans hp) (sub_pos.mpr hp) (fun a ω =>
    (cutoffKernel α β a 1 (N ω) l v q).toReal) ?hmem ?hb).imp ?_
  · intro a ha
    have hm := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := 1) l v).comp
      (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
    apply memLp_of_centered_integral hm.ennreal_toReal hp0
    apply ne_top_of_le_ne_top _ (small_kernel_centered hN hα hβ hβ1 ha.1 ha.2 hp hp2 hd v q hq)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW _))
  · intro a' ha' a ha hle
    apply (small_kernel_cauchy hN hα hβ hβ1 ha'.1 hle ha.2 hp hp2 hd v q hq).trans_eq
    rw [ENNReal.ofReal_toReal hB,ENNReal.ofReal_mul (Real.rpow_nonneg hβ _)]
    unfold B
    ring

  · intro Z hZ a ha
    simpa only [ENNReal.ofReal_toReal hB] using hZ a ha

/-- The flat Lᵖ limit and a bound uniform in space and on finite time horizons. -/
theorem exists_small_field_limit (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∃ U : Lp ℝ (ENNReal.ofReal p) P, ∀ a ∈ Ioc (0:ℝ) 1,
      eLpNorm (fun ω => (cutoffSol α β a 1 (N ω) q).toReal-U ω) (ENNReal.ofReal p) P ≤
        (ENNReal.ofReal (β^p*(2*Real.exp (smallMarkRate d α p*q.1))) *
          ENNReal.ofReal (a^(p-α))) ^ (1/p) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  apply lpLimit_of_moment (hα.trans hp) (sub_pos.mpr hp)
  · intro a ha
    have hm := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := 1)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
    apply memLp_of_centered_integral hm.ennreal_toReal hp0
    apply ne_top_of_le_ne_top _ (small_field_centered hN hα hβ hβ1 ha.1 ha.2 hp hp2 hd q hq)
    simp only [heatMomentEnvelope,ENNReal.one_rpow,mul_one]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · intro a' ha' a ha hle
    apply (small_field_cauchy hN hα hβ hβ1 ha'.1 hle ha.2 hp hp2 hd q hq).trans_eq
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hβ _),ENNReal.ofReal_mul (Real.rpow_nonneg hβ _)]
    ring

end StablePAM
