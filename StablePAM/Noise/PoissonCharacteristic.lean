import StablePAM.Moments.GeneralMoment
import PoissonRM.FiniteConfig
import PoissonRM.Uniqueness
import Mathlib.Analysis.Complex.Trigonometric

/-! Characteristic functional of a nonnegative deterministic integrable amplitude. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM

noncomputable def charWave (u x : ℝ) : ℂ := Complex.exp (((u*x : ℝ):ℂ)*Complex.I)

theorem continuous_charWave (u : ℝ) : Continuous (charWave u) := by unfold charWave; fun_prop

@[simp] theorem norm_charWave (u x : ℝ) : ‖charWave u x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma measurable_integral_nonnegative {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) : Measurable (fun m : Measure E => ∫ x, f x ∂m) := by
  have e (m : Measure E) := integral_eq_lintegral_of_nonneg_ae (μ := m) (ae_of_all _ hp) hf.aestronglyMeasurable
  simp_rw [e]
  exact (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal

private lemma charWave_sub_one_le (u x : ℝ) : ‖charWave u x - 1‖ ≤ |u| * |x| := by
  have h : LipschitzWith 1 (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ)
    · exact fun v => ((((hasDerivAt_id (v:ℂ)).comp_ofReal).mul_const Complex.I).cexp).differentiableAt
    · intro v
      have hd : HasDerivAt (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I))
          (Complex.exp ((v:ℂ)*Complex.I)*Complex.I) v := by
        simpa using! (((hasDerivAt_id (v:ℂ)).mul_const Complex.I).cexp).comp_ofReal
      rw [hd.deriv]
      change ‖Complex.exp ((v:ℂ)*Complex.I)*Complex.I‖ ≤ (1:ℝ)
      simp [Complex.norm_exp_ofReal_mul_I]
  have H := h.dist_le_mul (u*x) 0
  simpa [charWave,dist_eq_norm,abs_mul,Real.norm_eq_abs] using H

theorem finite_poisson_characteristic {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (u : ℝ) :
    (∫ m, charWave u (∫ x, f x ∂m) ∂poissonRMFinite μ) = Complex.exp (∫ x, charWave u (f x)-1 ∂μ) := by
  have hm : Measurable (fun m : Measure E => charWave u (∫ x, f x ∂m)) := (continuous_charWave u).measurable.comp (measurable_integral_nonnegative hf hp)
  have hI := Integrable.of_bound (μ := poissonRMFinite μ) hm.aestronglyMeasurable 1 (ae_of_all _ fun m => (norm_charWave _ _).le)
  have hF : Integrable (fun x => charWave u (f x)) μ := Integrable.of_bound (μ := μ) ((continuous_charWave u).measurable.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_charWave _ _).le)
  have hconf (k : ℕ) (v : Fin k → E) : charWave u (∫ x, f x ∂diracSum v) = ∏ l, charWave u (f (v l)) := by
    rw [diracSum,integral_finsetSum_measure]
    · simp_rw [integral_dirac' f _ hf.stronglyMeasurable]
      simp only [charWave,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    · exact fun i _ => integrable_dirac' hf.stronglyMeasurable eNorm_lt_top
  have term (k : ℕ) : (∫ m, charWave u (∫ x, f x ∂m)
      ∂(poissonWeight μ k • (Measure.pi fun _ : Fin k => μ).map diracSum)) =
      ((Real.exp (-(μ univ).toReal)/k.factorial : ℝ):ℂ) * (∫ x, charWave u (f x) ∂μ)^k := by
    rw [integral_smul_measure,integral_map (measurable_diracSum k).aemeasurable hm.aestronglyMeasurable,
      toReal_poissonWeight,Complex.real_smul]
    simp_rw [hconf]
    rw [integral_fintype_prod_eq_pow (fun y : E => charWave u (f y)),Fintype.card_fin]
  unfold poissonRMFinite at hI ⊢
  rw [integral_sum_measure hI]
  simp_rw [term]
  rw [tsum_exp_neg_div_factorial_mul_pow_complex,integral_sub hF (integrable_const _),integral_const,
    Complex.real_smul,mul_one,measureReal_def]

/-- The exponential formula holds for any Mecke noise and every deterministic
nonnegative integrable amplitude, including intensities of infinite total mass. -/
theorem poisson_characteristic {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ] (hN : SatisfiesMecke N P μ)
    {f : Atom X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f μ) (u : ℝ) :
    (∫ ω, charWave u (∫ x, f x ∂N ω) ∂P) = Complex.exp (∫ x, charWave u (f x)-1 ∂μ) := by
  let A := spanningSets μ
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_spanningSets μ n
  have hmono : Monotone A := monotone_spanningSets μ
  have hU : ⋃ n, A n = univ := iUnion_spanningSets μ
  have hm := (continuous_charWave u).measurable.comp (measurable_integral_nonnegative hf hp)
  have he (n : ℕ) : (∫ ω, charWave u (∫ x in A n, f x ∂N ω) ∂P) =
      Complex.exp (∫ x in A n, charWave u (f x)-1 ∂μ) := by
    letI : IsFiniteMeasure (μ.restrict (A n)) := ⟨by simpa using measure_spanningSets_lt_top μ n⟩
    have hmap := (map_eq_of_satisfiesMecke (satisfiesMecke_restrict hN (hA n))
      (satisfiesMecke_finConfig (μ.restrict (A n)))).trans (map_finConfigMeasure _)
    rw [← finite_poisson_characteristic (μ.restrict (A n)) hf hp u,← hmap]
    exact (integral_map (N.restrict (hA n)).measurable.aemeasurable hm.aestronglyMeasurable).symm
  have hexp : Integrable (fun x => charWave u (f x)-1) μ := (hi.abs.const_mul |u|).mono'
    (((continuous_charWave u).measurable.comp hf).sub_const 1).aestronglyMeasurable
    (ae_of_all _ fun x => charWave_sub_one_le u (f x))
  have hlim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (Q : Measure (Atom X)) (g : Atom X → F) (hg : Integrable g Q) :
      Tendsto (fun n => ∫ x in A n, g x ∂Q) atTop (𝓝 (∫ x, g x ∂Q)) := by
    have h := tendsto_setIntegral_of_monotone (μ := Q) (f := g) hA hmono hg.integrableOn
    simpa only [hU,Measure.restrict_univ] using h
  have hE : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ∂P) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    simpa using hN.mecke (fun x _ => ENNReal.ofReal (f x)) (hf.ennreal_ofReal.comp measurable_fst)
      (hf.ennreal_ofReal.comp measurable_fst)
  have hfin := ae_lt_top (hf.ennreal_ofReal.lintegral_kernel) (hE.trans_ne
    (ne_top_of_le_ne_top hi.2.ne (lintegral_mono fun x => by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))))
  have hL : Tendsto (fun n => ∫ ω, charWave u (∫ x in A n, f x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, charWave u (∫ x, f x ∂N ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => (hm.comp (N.restrict (hA n)).measurable).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun _ => (norm_charWave _ _).le
    · filter_upwards [hfin] with ω hω
      apply (continuous_charWave u).continuousAt.tendsto.comp
      apply hlim (N ω) f ⟨hf.aestronglyMeasurable,?_⟩
      simpa only [hasFiniteIntegral_iff_enorm,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp _)] using! hω
  simp_rw [he] at hL
  exact tendsto_nhds_unique hL (Complex.continuous_exp.continuousAt.tendsto.comp (hlim μ _ hexp))

/-- Subtraction of the deterministic compensator adds the linear term in the exponent. -/
theorem compensated_poisson_characteristic {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ] (hN : SatisfiesMecke N P μ)
    {f : Atom X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f μ) (u : ℝ) :
    (∫ ω, charWave u ((∫ x, f x ∂N ω) - ∫ x, f x ∂μ) ∂P) =
      Complex.exp (∫ x, charWave u (f x)-1-((u*f x:ℝ):ℂ)*Complex.I ∂μ) := by
  have he (a b : ℝ) : charWave u (a-b) = charWave u a * Complex.exp (-((u*b:ℝ):ℂ)*Complex.I) := by
    unfold charWave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h₁ : Integrable (fun x => charWave u (f x)-1) μ := (hi.abs.const_mul |u|).mono'
    (((continuous_charWave u).measurable.comp hf).sub_const 1).aestronglyMeasurable
    (ae_of_all _ fun x => charWave_sub_one_le u (f x))
  have h₂ : Integrable (fun x => ((u*f x:ℝ):ℂ)*Complex.I) μ :=
    ((hi.const_mul u).ofReal).mul_const _
  simp_rw [he]
  rw [integral_mul_const,poisson_characteristic hN hf hp hi u,← Complex.exp_add,
    integral_sub h₁ h₂,integral_mul_const,integral_complex_ofReal,integral_const_mul]
  congr 1
  ring

end StablePAM
