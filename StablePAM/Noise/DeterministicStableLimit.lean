import StablePAM.Noise.DeterministicMarks
import StablePAM.Moments.SmallMarkLimit
import StablePAM.Solution.Stationary

/-! A compensated deterministic Lévy integral on the given Poisson space, as the
limit of the actual mark cutoffs for every nonnegative spatial amplitude in L¹∩Lᵖ. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α p : ℝ}

noncomputable def detMarkIntegral (α : ℝ) (g : SpaceTime d → ℝ) (I : Set ℝ) (m : Measure (Atom (Fin d → ℝ))) : ℝ :=
  compInt (fun w _ => markAmplitude g I w) (intensity d α) m

theorem measurable_detMarkIntegral {g : SpaceTime d → ℝ} (hg : Measurable g) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun ω => detMarkIntegral α g I (N ω)) :=
  measurable_compInt_kernel N ((measurable_markAmplitude hg hI).comp measurable_fst)

private theorem detMarkIntegral_moment (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) {g : SpaceTime d → ℝ}
    (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hi : Integrable g)
    (hgp : Integrable (fun q => g q ^ p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 < a → 0 < b →
       (∫⁻ ω, ‖detMarkIntegral α g (Ioc a b) (N ω)‖ₑ^p ∂P) ≤ ENNReal.ofReal C*ENNReal.ofReal (b^(p-α)) := by
  let D := p*(2^p/(2-p)+2^(p+1)/(p-1))
  let G := ∫ q, g q ^ p
  have hD : 0 ≤ D := by dsimp [D]; positivity [zero_lt_one.trans (ha.trans hp),sub_pos.mpr hp2,sub_pos.mpr (ha.trans hp)]
  have hG : 0 ≤ G := integral_nonneg fun q => Real.rpow_nonneg (hg0 q) _
  have hA : 0 ≤ α/(p-α) := div_nonneg (zero_lt_one.trans ha).le (sub_pos.mpr hp).le
  refine ⟨D*G*(α/(p-α)),by positivity,?_⟩
  intro a b hcut hb
  let F := markAmplitude g (Ioc a b)
  have hFm : Measurable F := measurable_markAmplitude hg measurableSet_Ioc
  have hFi := integrable_markAmplitude hi (integrable_mark_band ha hcut (b := b))
  have H := lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    MeasurableSet.univ (G := fun w _ => F w) (hFm.comp measurable_fst) (fun _ _ h => (h trivial).elim)
    (fun _ _ _ _ => rfl) (by simpa using hFi.2.ne) (ha.trans hp) hp2
  simp only [lintegral_const,measure_univ,mul_one,one_mul] at H
  apply H.trans
  have he := lintegral_markAmplitude_power hg measurableSet_Ioc
    (show Ioc a b ⊆ Ioi 0 from fun z hz => hcut.trans hz.1) hg0 (zero_lt_one.trans (ha.trans hp)) α
  change ENNReal.ofReal D * (∫⁻ w, ‖markAmplitude g (Ioc a b) w‖ₑ^p ∂intensity d α) ≤ _
  rw [he,← ofReal_integral_eq_lintegral_ofReal hgp (ae_of_all _ fun q => Real.rpow_nonneg (hg0 q) _)]
  have hsub := lintegral_mono_set (μ := levyMeasure α) (f := fun z => ENNReal.ofReal (z^p))
    (show Ioc a b ⊆ Ioc 0 b from Ioc_subset_Ioc_left hcut.le)
  rw [lintegral_levy_small_power (zero_lt_one.trans ha).le hp hb] at hsub
  calc
    _ ≤ ENNReal.ofReal D*(ENNReal.ofReal G*ENNReal.ofReal (α/(p-α)*b^(p-α))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hsub)
    _ = _ := by rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_mul (mul_nonneg hD hG),ENNReal.ofReal_mul hD]; ac_rfl

private theorem markIntegral_sub_band (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) {g : SpaceTime d → ℝ} (hg : Measurable g) (hi : Integrable g)
    {a b c : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ω ∂P, detMarkIntegral α g (Ioc a c) (N ω)-detMarkIntegral α g (Ioc b c) (N ω) =
      detMarkIntegral α g (Ioc a b) (N ω) := by
  have hA := integrable_markAmplitude hi (integrable_mark_band ha ha0 (b := c))
  have hB := integrable_markAmplitude hi (integrable_mark_band ha (ha0.trans_le hab) (b := c))
  have hmeas {l r : ℝ} := measurable_markAmplitude hg (measurableSet_Ioc (a := l) (b := r))
  filter_upwards [ae_integrable_deterministic hN hmeas hA,ae_integrable_deterministic hN hmeas hB] with ω hωa hωb
  have he (z : Atom (Fin d → ℝ)) : markAmplitude g (Ioc a c) z - markAmplitude g (Ioc b c) z =
      markAmplitude g (Ioc a b) z := by
    unfold markAmplitude
    simp only [indicator,mem_Ioc]
    split_ifs <;> simp_all <;> grind
  rw [detMarkIntegral,detMarkIntegral,← compInt_sub (G₁ := fun z _ => markAmplitude g (Ioc a c) z)
    (G₂ := fun z _ => markAmplitude g (Ioc b c) z) hωa hωb hA hB]
  simp only [he,detMarkIntegral]

/-- Every lower mark cutoff converges to the same Lᵖ small-jump integral with an explicit error. -/
theorem exists_small_detMarkIntegral (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) {g : SpaceTime d → ℝ}
    (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hi : Integrable g)
    (hgp : Integrable (fun q => g q ^ p)) :
    ∃ X : Lp ℝ (ENNReal.ofReal p) P, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1,
      eLpNorm (fun ω => detMarkIntegral α g (Ioc a 1) (N ω)-X ω) (ENNReal.ofReal p) P ≤
      (ENNReal.ofReal C*ENNReal.ofReal (a^(p-α)))^(1/p) := by
  obtain ⟨C,hC,H⟩ := detMarkIntegral_moment hN ha hp hp2 hg hg0 hi hgp
  have hm (a : ℝ) : Measurable fun ω => detMarkIntegral α g (Ioc a 1) (N ω) := measurable_detMarkIntegral hg measurableSet_Ioc
  obtain ⟨X,hX⟩ := lpLimit_of_moment (P := P) (C := C) (ha.trans hp) (sub_pos.mpr hp) (fun a ω => detMarkIntegral α g (Ioc a 1) (N ω)) (fun a ha' => by
    apply memLp_of_centered_integral (P := P) (m := 0) (hm a) (zero_lt_one.trans (ha.trans hp))
    simpa only [sub_zero] using ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (H ha'.1 (show (0:ℝ)<1 by norm_num))) (fun a ha' b hb hab => by
    have he := markIntegral_sub_band hN ha hg hi ha'.1 hab hb.2
    apply (lintegral_congr_ae (he.mono fun ω h => congrArg (fun x : ℝ => ‖x‖ₑ^p) h)).le.trans
    exact H ha'.1 hb.1)
  exact ⟨X,C,hC,hX⟩

end StablePAM
