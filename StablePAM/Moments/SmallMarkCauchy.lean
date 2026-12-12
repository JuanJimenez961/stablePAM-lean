import StablePAM.Moments.SmallMarkDifference
import StablePAM.Moments.WeightedVolterra

/-! Quantitative Cauchy estimates for the two small-mark fields. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a a' p l : ℝ}
  {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}

noncomputable def smallMarkRate (d : ℕ) (α p : ℝ) :=
  momentRate d (p-1) (4*((α/(p-α))*(1+poissonMomentCost p)))

/-- Exponential rate for a uniform bound M on the p-th power of the coupling. -/
noncomputable def boundedSmallMarkRate (d : ℕ) (α p M : ℝ) :=
  momentRate d (p-1) (4*((α/(p-α)*M)*(1+poissonMomentCost p)))

private lemma cost_nonneg (hp : 1 < p) (hp2 : p < 2) : 0 ≤ poissonMomentCost p := by
  unfold poissonMomentCost
  positivity [sub_pos.mpr hp2,sub_pos.mpr hp,zero_lt_one.trans hp]

private lemma convolution_of_le {D W : ℝ × (Fin d → ℝ) → ℝ≥0∞} (l p : ℝ) (q : ℝ × (Fin d → ℝ))
    {k : ℝ} (h : ∀ u : ℝ × (Fin d → ℝ), l ≤ u.1 → D u ≤ ENNReal.ofReal k * W u) :
    (∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p * D (s,y)) ≤
      ENNReal.ofReal k * ∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p * W (s,y) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  exact (mul_le_mul' le_rfl (h (s,y) hs.1.le)).trans_eq (mul_left_comm _ _ _)

private lemma cauchy_from_envelope (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {M : ℝ} (hM : 1 ≤ M) (hβM : β^p ≤ M) (ha' : 0 < a') (haa : a' ≤ a) (ha : a ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (hg : IsHarmonic heat volume l g)
    (hf : ∀ u, g u ≠ ∞)
    (hraw : ∀ k ∈ Ioc (0:ℝ) 1, ∀ u : ℝ × (Fin d → ℝ), l ≤ u.1 →
      ∫⁻ ω, sol heat (weight β k 1) l g (mass α β k 1) (N ω) u ^ p ∂P ≤
        heatMomentEnvelope l (boundedSmallMarkRate d α p M) p g u)
    (hc : ∀ q : ℝ × (Fin d → ℝ), (∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p *
      heatMomentEnvelope l (boundedSmallMarkRate d α p M) p g (s,y)) ≤
      ENNReal.ofReal (heatMomentCost d p (boundedSmallMarkRate d α p M)) * heatMomentEnvelope l (boundedSmallMarkRate d α p M) p g q)
    (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) :
    (∫⁻ ω, ‖(sol heat (weight β a' 1) l g (mass α β a' 1) (N ω) q).toReal -
      (sol heat (weight β a 1) l g (mass α β a 1) (N ω) q).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (β^p*a^(p-α)) * heatMomentEnvelope l (boundedSmallMarkRate d α p M) p g q := by
  let W := heatMomentEnvelope l (boundedSmallMarkRate d α p M) p g
  let U := smallProfile α β a' l g
  let V := smallProfile α β a l g
  let D := fun u => ∫⁻ ω, ‖U u (N ω)-V u (N ω)‖ₑ^p ∂P
  let K := α/(p-α)*M
  let C := poissonMomentCost p
  let A := heatMomentCost d p (boundedSmallMarkRate d α p M)
  let ε := β^p*a^(p-α)
  have hp1 := hα.trans hp
  have hp0 := (zero_lt_one.trans hp1).le
  have hC : 0 ≤ C := cost_nonneg hp1 hp2
  have hK0 := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le
  have hK : 0 ≤ K := mul_nonneg hK0 (zero_le_one.trans hM)
  have hk : 0 ≤ 4*(K*(1+C)) := by positivity
  have hr : 0 < boundedSmallMarkRate d α p M := momentRate_pos hk hd
  have hΓ := (Real.Gamma_pos_of_pos (sub_pos.mpr hd)).le
  have hA : 0 ≤ A := by dsimp [A,heatMomentCost]; positivity
  have hε : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg hβ _) (Real.rpow_nonneg (ha'.trans_le haa).le _)
  have hcontract : C*K*A ≤ 1/2 := by
    have he := momentRate_spec (d := d) hk hd
    change 2 * (4*(K*(1+C))) * ((1/boundedSmallMarkRate d α p M)^(1-(d:ℝ)*(p-1)/2)*Real.Gamma (1-(d:ℝ)*(p-1)/2)) ≤ 1 at he
    have hE : 0 ≤ (1/boundedSmallMarkRate d α p M)^(1-(d:ℝ)*(p-1)/2)*Real.Gamma (1-(d:ℝ)*(p-1)/2) := by positivity
    dsimp only [A,heatMomentCost]
    nlinarith [mul_nonneg hK hE]
  have hRU (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) (u : ℝ × (Fin d → ℝ)) (hu : l ≤ u.1) :
      ∫⁻ ω, ‖smallProfile α β k l g u (N ω)‖ₑ ^ p ∂P ≤ W u := by
    apply le_trans _ (hraw k hk u hu)
    apply lintegral_mono_ae
    filter_upwards [ae_finitize_eq hN] with ω h
    simp only [smallProfile,profileVersion,h,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0
  have hm (k : ℝ) (u : ℝ × (Fin d → ℝ)) : Measurable fun ω => ‖smallProfile α β k l g u (N ω)‖ₑ^p := by
    have h := (measurable_profileVersion α (measurable_weight β k 1) l (mass α β k 1) hg.measurable).comp
      (measurable_const.prodMk N.measurable : Measurable (fun ω : Ω => (u,N ω)))
    exact h.eNorm.pow_const p
  have h0 (u : ℝ × (Fin d → ℝ)) (hu : l ≤ u.1) : D u ≤ ENNReal.ofReal (2^(p-1)*2) * W u := by
    calc
      _ ≤ ∫⁻ ω, (2:ℝ≥0∞)^(p-1) * (‖U u (N ω)‖ₑ^p+‖V u (N ω)‖ₑ^p) ∂P := lintegral_mono fun ω =>
        (ENNReal.rpow_le_rpow eNorm_sub_le hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1.le)
      _ ≤ (2:ℝ≥0∞)^(p-1) * (W u+W u) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1.le) (by norm_num)),
          lintegral_add_left (hm a' u)]
        exact mul_le_mul' le_rfl (add_le_add (hRU a' ⟨ha',haa.trans ha⟩ u hu) (hRU a ⟨ha'.trans_le haa,ha⟩ u hu))
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (sub_nonneg.mpr hp1.le)]
        norm_num
        ring
  have hs (k : ℝ) (hk : 0 ≤ k) (hD : ∀ u : ℝ × (Fin d → ℝ), l ≤ u.1 → D u ≤ ENNReal.ofReal k * W u)
      (u : ℝ × (Fin d → ℝ)) (hu : l ≤ u.1) : D u ≤ ENNReal.ofReal (ε/2+k/2) * W u := by
    let conv := fun f : (ℝ × (Fin d → ℝ) → ℝ≥0∞) => ∫⁻ s in Ioo l u.1, ∫⁻ y, heat (u.1-s) u.2 y^p * f (s,y)
    have h1 : conv D ≤ ENNReal.ofReal k * (ENNReal.ofReal A * W u) :=
      (convolution_of_le l p u hD).trans (mul_le_mul' le_rfl (hc u))
    have h2 : conv (fun v => ∫⁻ ω, ‖U v (N ω)‖ₑ^p ∂P) ≤ ENNReal.ofReal A * W u :=
      (setLIntegral_mono' measurableSet_Ioo (fun s h => lintegral_mono (fun y =>
        mul_le_mul' (le_rfl (a := heat (u.1-s) u.2 y^p)) (hRU a' ⟨ha',haa.trans ha⟩ (s,y) h.1.le)))).trans (hc u)
    have hm1 := lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ (ha'.trans_le haa).le hp (b := 1)
    have hmk : (∫⁻ z, weight β a 1 z ^ p ∂levyMeasure α) ≤ ENNReal.ofReal K := by
      apply hm1.trans
      simp only [Real.one_rpow,mul_one]
      apply ENNReal.ofReal_le_ofReal
      change α*β^p/(p-α) ≤ α/(p-α)*M
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hβM hK0
    have hms : (∫⁻ z, weight β a' a z ^ p ∂levyMeasure α) ≤ ENNReal.ofReal (K*ε) := by
      apply (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha'.le hp).trans
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (α/(p-α))*ε := by dsimp only [ε]; ring
        _ ≤ K*ε := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK0 hM) hε
    have he := smallProfile_difference_step hN hα hβ ha' haa ha hp1 hp2 hg u hu (hf u)
    apply he.trans
    calc
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal K * (ENNReal.ofReal k * (ENNReal.ofReal A * W u)) +
          ENNReal.ofReal (K*ε) * (ENNReal.ofReal A * W u)) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' hmk h1) (mul_le_mul' hms h2))
      _ = ENNReal.ofReal (C*K*A*(k+ε)) * W u := by
        rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hK) hA),
          ENNReal.ofReal_mul (mul_nonneg hC hK),ENNReal.ofReal_mul hC,ENNReal.ofReal_add hk hε]
        ring
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        nlinarith [mul_le_mul_of_nonneg_right hcontract (add_nonneg hk hε)]
  have hfin : W q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 (hf q))
  have hdif := le_of_weighted_iteration (S := {u : ℝ × (Fin d → ℝ) | l ≤ u.1}) D W (b := ε/2)
    (by positivity) (by positivity) h0 hs q hq hfin
  rw [show 2*(ε/2)=ε by ring] at hdif
  apply le_trans _ hdif
  apply lintegral_mono_ae
  filter_upwards [ae_finitize_eq hN] with ω h
  simp only [U,V,smallProfile,profileVersion,h,le_refl]

private lemma bounded_mark_rate (hα : 1 < α) (hβ : 0 ≤ β) {M : ℝ} (hβM : β^p ≤ M) (ha : 0 ≤ a)
    (hp : α < p) (hp2 : p < 2) :
    (∫⁻ z, weight β a 1 z ^ p ∂levyMeasure α) ≤ ENNReal.ofReal ((α/(p-α)*M)*(1+poissonMomentCost p)) := by
  apply (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha hp).trans
  simp only [Real.one_rpow,mul_one]
  apply ENNReal.ofReal_le_ofReal
  have hK := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le
  have hM0 := (Real.rpow_nonneg hβ p).trans hβM
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_left hβM hK).trans
    (le_mul_of_one_le_right (mul_nonneg hK hM0) (by linarith [cost_nonneg (hα.trans hp) hp2]))

private lemma bounded_parameter_nonneg {M : ℝ} (hM : 1 ≤ M) (hα : 1 < α) (hp : α < p) (hp2 : p < 2) :
    0 ≤ (α/(p-α)*M)*(1+poissonMomentCost p) :=
  mul_nonneg (mul_nonneg (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le) (zero_le_one.trans hM))
    (by linarith [cost_nonneg (hα.trans hp) hp2])

theorem bounded_small_kernel_moment (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {M : ℝ} (hM : 1 ≤ M) (hβM : β^p ≤ M) {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (v : Fin d → ℝ) (u : ℝ × (Fin d → ℝ)) (hu : l ≤ u.1) :
    (∫⁻ ω, cutoffKernel α β k 1 (N ω) l v u ^ p ∂P) ≤
      heatMomentEnvelope l (boundedSmallMarkRate d α p M) p (kprof heat l v) u := by
  have hK := bounded_parameter_nonneg hM hα hp hp2
  have h := lintegral_solK_heat_rpow_le (meckeAfter_of_satisfiesMecke hN l) (measurable_weight β k 1)
    (mass_nonneg hα hβ hk.1 hk.2) (lintegral_weight hα hβ hk.1 hk.2) (θ := p-1) (by linarith)
    (by linarith) hd hK (by simpa only [show 1+(p-1)=p by ring] using bounded_mark_rate hα hβ hβM hk.1.le hp hp2) v u hu
  simp only [show 1+(p-1)=p by ring,measure_univ,one_mul] at h
  exact h

theorem bounded_small_field_moment (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {M : ℝ} (hM : 1 ≤ M) (hβM : β^p ≤ M) {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (u : ℝ × (Fin d → ℝ)) (hu : 0 ≤ u.1) :
    (∫⁻ ω, cutoffSol α β k 1 (N ω) u ^ p ∂P) ≤
      heatMomentEnvelope 0 (boundedSmallMarkRate d α p M) p (fun _ => 1) u := by
  have hK := bounded_parameter_nonneg hM hα hp hp2
  have hk' := (bounded_mark_rate hα hβ hβM hk.1.le hp hp2).trans (ENNReal.ofReal_le_ofReal
    (show (α/(p-α)*M)*(1+poissonMomentCost p) ≤ 4*((α/(p-α)*M)*(1+poissonMomentCost p)) by linarith))
  have h := lintegral_sol_heat_rpow_le hN (measurable_weight β k 1) (mass_nonneg hα hβ hk.1 hk.2)
    (lintegral_weight hα hβ hk.1 hk.2) (θ := p-1) (by linarith) (by linarith) hd
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK) (by simpa only [show 1+(p-1)=p by ring] using hk') u hu
  simpa only [cutoffSol,heatMomentEnvelope,boundedSmallMarkRate,ENNReal.one_rpow,mul_one,sub_zero,show 1+(p-1)=p by ring] using h

/-- The Cauchy inequality in Lemma 2.3, in p-th moment form. The rate depends
only on d, α, p and the chosen bound on the coupling. Taking p-th roots gives β a^((p-α)/p) times the heat kernel. -/
theorem bounded_small_kernel_cauchy (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {M : ℝ} (hM : 1 ≤ M) (hβM : β^p ≤ M) (ha' : 0 < a') (haa : a' ≤ a) (ha : a ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (v : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) :
    (∫⁻ ω, ‖(cutoffKernel α β a' 1 (N ω) l v q).toReal -
      (cutoffKernel α β a 1 (N ω) l v q).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (β^p*a^(p-α)) * heatMomentEnvelope l (boundedSmallMarkRate d α p M) p (kprof heat l v) q := by
  have hK := bounded_parameter_nonneg hM hα hp hp2
  have hr : 0 < boundedSmallMarkRate d α p M := momentRate_pos (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK) hd
  apply cauchy_from_envelope hN hα hβ hM hβM ha' haa ha hp hp2 hd (isHarmonic_kprof heat isTransitionDensity_heat l v)
    (fun _ => ENNReal.ofReal_ne_top) _ (kernel_heatMomentConvolution (hα.trans hp) hd hr l v) q hq
  exact fun k hk u hu => bounded_small_kernel_moment hN hα hβ hM hβM hk hp hp2 hd v u hu

/-- The Cauchy inequality in Lemma 2.2, uniformly in space and on bounded time intervals. -/
theorem bounded_small_field_cauchy (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {M : ℝ} (hM : 1 ≤ M) (hβM : β^p ≤ M) (ha' : 0 < a') (haa : a' ≤ a) (ha : a ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    (∫⁻ ω, ‖(cutoffSol α β a' 1 (N ω) q).toReal - (cutoffSol α β a 1 (N ω) q).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (β^p*a^(p-α)) * ENNReal.ofReal (2*Real.exp (boundedSmallMarkRate d α p M*q.1)) := by
  have hK := bounded_parameter_nonneg hM hα hp hp2
  have hr : 0 < boundedSmallMarkRate d α p M := momentRate_pos (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK) hd
  have he := cauchy_from_envelope hN hα hβ hM hβM ha' haa ha hp hp2 hd (isHarmonic_one 0)
    (fun _ => ENNReal.one_ne_top) ?_ (flat_heatMomentConvolution (hα.trans hp) hd hr) q hq
  · simpa only [cutoffSol,heatMomentEnvelope,sub_zero,ENNReal.one_rpow,mul_one] using he
  · exact fun k hk u hu => bounded_small_field_moment hN hα hβ hM hβM hk hp hp2 hd u hu

theorem small_kernel_cauchy (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha' : 0 < a') (haa : a' ≤ a) (ha : a ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (v : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) :
    (∫⁻ ω, ‖(cutoffKernel α β a' 1 (N ω) l v q).toReal -
      (cutoffKernel α β a 1 (N ω) l v q).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (β^p*a^(p-α)) * heatMomentEnvelope l (smallMarkRate d α p) p (kprof heat l v) q := by
  have hm := Real.rpow_le_one hβ hβ1 (zero_lt_one.trans (hα.trans hp)).le
  simpa only [boundedSmallMarkRate,mul_one,smallMarkRate] using
    bounded_small_kernel_cauchy hN hα hβ (le_refl 1) hm ha' haa ha hp hp2 hd v q hq

theorem small_field_cauchy (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha' : 0 < a') (haa : a' ≤ a) (ha : a ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    (∫⁻ ω, ‖(cutoffSol α β a' 1 (N ω) q).toReal - (cutoffSol α β a 1 (N ω) q).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (β^p*a^(p-α)) * ENNReal.ofReal (2*Real.exp (smallMarkRate d α p*q.1)) := by
  have hm := Real.rpow_le_one hβ hβ1 (zero_lt_one.trans (hα.trans hp)).le
  simpa only [boundedSmallMarkRate,mul_one,smallMarkRate] using
    bounded_small_field_cauchy hN hα hβ (le_refl 1) hm ha' haa ha hp hp2 hd q hq

end StablePAM
