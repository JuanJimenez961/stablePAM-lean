import StablePAM.Noise.DeterministicStableLimit

/-! Construction on the specified noise, with convergence over all positive cutoffs. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α p : ℝ}

theorem detMarkIntegral_integrable {g : SpaceTime d → ℝ} (hg : Measurable g) {I : Set ℝ}
    (hI : MeasurableSet I) (hN : SatisfiesMecke N P (intensity d α)) (hi : Integrable (markAmplitude g I) (intensity d α)) :
    Integrable (fun ω => detMarkIntegral α g I (N ω)) P := by
  refine ⟨(measurable_detMarkIntegral hg hI).aestronglyMeasurable,?_⟩
  have h := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G := fun w _ => markAmplitude g I w) ((measurable_markAmplitude hg hI).comp measurable_fst)
    (fun _ _ h => (h trivial).elim) (fun _ _ _ _ => rfl)
  simp only [lintegral_const,measure_univ,mul_one] at h
  exact h.trans_lt (ENNReal.mul_lt_top (by norm_num) hi.2)

private lemma ae_band_add_tail (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) {g : SpaceTime d → ℝ} (hg : Measurable g) (hi : Integrable g)
    {a : ℝ} (h : a ∈ Ioc 0 1) :
    ∀ᵐ ω ∂P, detMarkIntegral α g (Ioc a 1) (N ω) + detMarkIntegral α g (Ioi 1) (N ω) =
      detMarkIntegral α g (Ioi a) (N ω) := by
  have hA := integrable_markAmplitude hi (integrable_mark_band ha h.1 (b := 1))
  have hB := integrable_markAmplitude hi (integrable_mark_above ha zero_lt_one)
  filter_upwards [ae_integrable_deterministic hN (measurable_markAmplitude hg measurableSet_Ioc) hA,
    ae_integrable_deterministic hN (measurable_markAmplitude hg measurableSet_Ioi) hB] with ω hωa hωb
  have he (w : Atom (Fin d → ℝ)) : markAmplitude g (Ioc a 1) w + markAmplitude g (Ioi 1) w = markAmplitude g (Ioi a) w := by
    unfold markAmplitude; simp only [indicator,mem_Ioc,mem_Ioi]
    split_ifs <;> simp_all <;> grind
  rw [detMarkIntegral,detMarkIntegral,← compInt_add (G₁ := fun z _ => markAmplitude g (Ioc a 1) z)
    (G₂ := fun z _ => markAmplitude g (Ioi 1) z) hωa hωb hA hB]
  simp only [he,detMarkIntegral]

/-- Adding back the absolutely integrable large jumps yields a measurable, integrable
limit on the original probability space, with L¹ convergence for arbitrary thresholds. -/
theorem exists_detMarkIntegral_L1 (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) {g : SpaceTime d → ℝ}
    (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hi : Integrable g)
    (hgp : Integrable (fun q => g q ^ p)) :
    ∃ X : Ω → ℝ, Measurable X ∧ Integrable X P ∧
      Tendsto (fun a => eLpNorm (fun ω => detMarkIntegral α g (Ioi a) (N ω)-X ω) 1 P) (𝓝[>] 0) (𝓝 0) ∧
      TendstoInMeasure P (fun a ω => detMarkIntegral α g (Ioi a) (N ω)) (𝓝[>] 0) X := by
  obtain ⟨Y,C,hC,hY⟩ := exists_small_detMarkIntegral hN ha hp hp2 hg hg0 hi hgp
  let J := fun ω => detMarkIntegral α g (Ioi 1) (N ω)
  have hmJ : Measurable J := measurable_detMarkIntegral hg measurableSet_Ioi
  have hiJ : Integrable J P := detMarkIntegral_integrable hg measurableSet_Ioi hN (integrable_markAmplitude hi (integrable_mark_above ha zero_lt_one))
  let X := fun ω => Y ω + J ω
  have hp1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal (ha.trans hp).le
  have hiY : Integrable (fun ω => Y ω) P := (Lp.memLp Y).integrable hp1
  have hmX : Measurable X := (Lp.stronglyMeasurable Y).measurable.add hmJ
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hδ := sub_pos.mpr hp
  have hpow : Tendsto (fun a : ℝ => a^(p-α)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hδ.ne'] using ((Real.continuous_rpow_const (Or.inl hδ)).continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hCpow := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (ENNReal.tendsto_ofReal hpow) (Or.inr ENNReal.ofReal_ne_top)
  have hm : Tendsto (fun a => (ENNReal.ofReal C*ENNReal.ofReal (a^(p-α)))^(1/p)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using
      (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp hCpow
  have hL : Tendsto (fun a => eLpNorm (fun ω => detMarkIntegral α g (Ioi a) (N ω)-X ω) 1 P) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm (Eventually.of_forall fun _ => bot_le)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with a ha0 ha1
    have ha' : a ∈ Ioc 0 1 := ⟨ha0,le_of_lt ha1⟩
    have he : (fun ω => detMarkIntegral α g (Ioi a) (N ω)-X ω) =ᵐ[P]
        fun ω => detMarkIntegral α g (Ioc a 1) (N ω)-Y ω := (ae_band_add_tail hN ha hg hi ha').mono fun ω hω => by
          dsimp only [X,J]; rw [← hω]; ring
    rw [eLpNorm_congr_ae he]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp1).trans (hY a ha')
  exact ⟨X,hmX,hiY.add hiJ,hL,tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top hL⟩

end StablePAM
