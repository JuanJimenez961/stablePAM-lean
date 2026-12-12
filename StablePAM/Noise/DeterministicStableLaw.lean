import StablePAM.Noise.DeterministicStableIntegral
import StablePAM.Noise.DeterministicStableSymbol

/-! The law of the deterministic stable integral on the original Mecke noise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α p : ℝ}

/-- Characteristic function of the full compensated integral for any measurable version
of the cutoff limit. The characteristic exponent contains the exact normalization. -/
theorem charFun_detMarkIntegral {g : SpaceTime d → ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q)
    (hi : Integrable g) (hgα : Integrable (fun q => g q^α))
    {X : Ω → ℝ} (hX : Measurable X)
    (hc : TendstoInMeasure P (fun a ω => detMarkIntegral α g (Ioi a) (N ω)) (𝓝[>] 0) X) (u : ℝ) :
    charFun (P.map X) u = Complex.exp (((∫ q, g q^α:ℝ):ℂ)*(stableNormalization α:ℂ)*standardStableExponent α u) := by
  obtain ⟨a,ha',H⟩ := hc.exists_seq_tendsto_ae'
  have hleft : Tendsto (fun n => ∫ ω, charWave u (detMarkIntegral α g (Ioi (a n)) (N ω)) ∂P)
      atTop (𝓝 (∫ ω, charWave u (X ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => ((continuous_charWave u).measurable.comp (measurable_detMarkIntegral hg measurableSet_Ioi)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => (norm_charWave _ _).le
    · exact H.mono fun ω hω => (continuous_charWave u).continuousAt.tendsto.comp hω
  have he (a : ℝ) (h : 0 < a) : (∫ ω, charWave u (detMarkIntegral α g (Ioi a) (N ω)) ∂P) =
      Complex.exp (∫ w, scaledCompensatedWave u (markAmplitude g (Ioi a) w) ∂intensity d α) :=
    compensated_poisson_characteristic hN (measurable_markAmplitude hg measurableSet_Ioi)
      (markAmplitude_nonneg hg0 (Ioi_subset_Ioi h.le)) (integrable_markAmplitude hi (integrable_mark_above ha h)) u
  have hright := Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_deterministic_cutoff_symbol hg hg0 hgα ha ha2 u).comp ha')
  have he' : (fun n => ∫ ω, charWave u (detMarkIntegral α g (Ioi (a n)) (N ω)) ∂P) =ᶠ[atTop]
      fun n => Complex.exp (∫ w, scaledCompensatedWave u (markAmplitude g (Ioi (a n)) w) ∂intensity d α) :=
    (show ∀ᶠ n in atTop, 0 < a n from ha' self_mem_nhdsWithin).mono fun n hn => he (a n) hn
  have heq := tendsto_nhds_unique (hleft.congr' he') hright
  rw [charFun_apply_real,integral_map hX.aemeasurable (by fun_prop)]
  simpa only [charWave,Complex.ofReal_mul] using heq

theorem charFun_standardStable_dilate {μ : Measure ℝ} [IsProbabilityMeasure μ] (hlaw : IsStandardStableLaw α μ)
    {σ : ℝ} (hσ : 0 ≤ σ) (ha : 0 < α) (u : ℝ) :
    charFun (μ.map (σ*·)) u = Complex.exp (((σ^α:ℝ):ℂ)*standardStableExponent α u) := by
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop)]
  rcases hσ.eq_or_lt with rfl | hs
  · simp [Real.zero_rpow ha.ne']
  · simpa only [stableFourierWave,zero_add,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,Complex.ofReal_mul] using
      stableFourierWave_eq hlaw hs u 0

/-- Existence, L¹ convergence, and exact law of the integral on the specified noise space.
The result includes the zero amplitude. -/
theorem exists_detStableIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlaw : IsStandardStableLaw α μ) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) {g : SpaceTime d → ℝ}
    (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hi : Integrable g)
    (hgα : Integrable (fun q => g q^α)) (hgp : Integrable (fun q => g q^p)) :
    ∃ X : Ω → ℝ, Measurable X ∧ Integrable X P ∧
      Tendsto (fun a => eLpNorm (fun ω => detMarkIntegral α g (Ioi a) (N ω)-X ω) 1 P) (𝓝[>] 0) (𝓝 0) ∧
      TendstoInMeasure P (fun a ω => detMarkIntegral α g (Ioi a) (N ω)) (𝓝[>] 0) X ∧
      P.map X = μ.map (((stableNormalization α * ∫ q, g q^α)^(1/α)) * ·) := by
  obtain ⟨X,hXm,hXi,hXl,hX⟩ := exists_detMarkIntegral_L1 hN ha hp hp2 hg hg0 hi hgp
  refine ⟨X,hXm,hXi,hXl,hX,Measure.ext_of_charFun (funext fun u => ?_)⟩
  have hα := zero_lt_one.trans ha
  have hV : 0 ≤ stableNormalization α * ∫ q, g q^α := mul_nonneg (stableNormalization_pos ha (hp.trans hp2)).le
    (integral_nonneg fun q => Real.rpow_nonneg (hg0 q) _)
  rw [charFun_detMarkIntegral hN ha (hp.trans hp2) hg hg0 hi hgα hXm hX,
    charFun_standardStable_dilate hlaw (Real.rpow_nonneg hV _) hα,← Real.rpow_mul hV,
    one_div_mul_cancel hα.ne',Real.rpow_one,Complex.ofReal_mul]
  congr 1
  ring

end StablePAM
