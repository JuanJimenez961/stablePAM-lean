import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Regularity of the standard, totally right-skewed stable law from its characteristic function. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM

/-- The scale-one, location-zero stable law with skewness one in the manuscript's
characteristic-function convention (for 1 < α < 2). -/
def IsStandardStableLaw (α : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ t : ℝ, charFun μ t = Complex.exp (-((|t|^α : ℝ) : ℂ) +
    ((|t|^α * Real.sign t * Real.tan (Real.pi*α/2) : ℝ) : ℂ)*Complex.I)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

theorem norm_charFun_standardStableLaw (h : IsStandardStableLaw α μ) (t : ℝ) :
    ‖charFun μ t‖ = Real.exp (-(|t|^α)) := by
  rw [h t,Complex.norm_exp]; simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

private lemma charFun_one_bound (h : IsStandardStableLaw α μ) (t : ℝ) :
    ‖1-charFun μ t‖ ≤ (2*(1+|Real.tan (Real.pi*α/2)|))*|t|^α := by
  let r := |t|^α
  let b := Real.tan (Real.pi*α/2)
  let z : ℂ := -(r:ℂ) + ((r*Real.sign t*b : ℝ):ℂ)*Complex.I
  have hr : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) _
  have hs : |Real.sign t| ≤ 1 := by
    rcases lt_trichotomy t 0 with e|rfl|e <;> simp [*,Real.sign_of_neg,Real.sign_of_pos]
  have hz : ‖z‖ ≤ (1+|b|)*r := by
    apply (norm_add_le _ _).trans
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_mul,
      Complex.norm_I,mul_one,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hs hr, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hr) (abs_nonneg b)]
  change _ ≤ 2*(1+|b|)*r
  by_cases e : ‖z‖ ≤ 1
  · rw [h t,norm_sub_rev]
    exact (Complex.norm_exp_sub_one_le e).trans (by linarith)
  · have hle := norm_sub_le (1 : ℂ) (charFun μ t)
    have hn := norm_charFun_le_one (μ := μ) t
    rw [norm_one] at hle
    linarith

lemma stable_tail_bound (h : IsStandardStableLaw α μ) (ha : 0 < α) {r : ℝ} (hr : 0 < r) :
    μ.real {x | r < |x|} ≤ (4*(1+|Real.tan (Real.pi*α/2)|)*2^α)*r^(-α) := by
  let K := 2*(1+|Real.tan (Real.pi*α/2)|)
  let b := 2*r⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hI : ‖∫ t in -b..b, 1-charFun μ t‖ ≤ K*b^α*|b- -b| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by linarith : -b ≤ b)] at ht
    exact (charFun_one_bound h t).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨ht.1.le,ht.2⟩) ha.le) (by positivity))
  have e := measureReal_abs_gt_le_integral_charFun (μ := μ) hr
  change μ.real _ ≤ 2⁻¹*r*‖∫ t in (-2*r⁻¹)..b, 1-charFun μ t‖ at e
  rw [show -2*r⁻¹ = -b by dsimp [b]; ring] at e
  apply e.trans ((mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_)
  rw [abs_of_nonneg (by linarith : 0 ≤ b- -b)]
  dsimp only [b,K]
  rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  field_simp
  <;> ring

/-- Stable laws of index greater than one have finite first absolute moment. -/
theorem integrable_id_of_standardStableLaw (h : IsStandardStableLaw α μ) (ha : 1 < α) :
    Integrable (fun x : ℝ => x) μ := by
  let K := 4*(1+|Real.tan (Real.pi*α/2)|)*2^α
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨aestronglyMeasurable_id,?_⟩
  change (∫⁻ x, ‖x‖ₑ ∂μ) < ∞
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall abs_nonneg) (by fun_prop)]
  have split : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext t; simp only [mem_Ioi,mem_union,mem_Ioc]; grind
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr fun _ ha hb => (not_lt.mpr ha.2) hb
  rw [split,lintegral_union measurableSet_Ioi hd]
  apply ENNReal.add_lt_top.mpr
  constructor
  · apply lt_of_le_of_lt (lintegral_mono fun _ => (measure_mono (subset_univ _) : μ _ ≤ μ univ)) ?_
    simp [Real.volume_Ioc]
  · have hint : IntegrableOn (fun t : ℝ => K*t^(-α)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul K
    apply lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)) (lt_of_le_of_lt (lintegral_mono fun t => Real.ofReal_le_eNorm _) hint.hasFiniteIntegral)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (stable_tail_bound h (by linarith) (by exact lt_trans zero_lt_one ht))


theorem integrable_charFun_of_standardStableLaw (h : IsStandardStableLaw α μ) (ha : 0 < α) :
    Integrable (charFun μ) := by
  apply (integrable_norm_iff (by fun_prop)).mp
  simp_rw [norm_charFun_standardStableLaw h]
  let f := fun t : ℝ => Real.exp (-(|t|^α))
  have hi : IntegrableOn f (Ioi 0) := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (b := 1) (by norm_num) ha (by norm_num)
    exact hi.congr_fun (fun t ht => by simp [f,abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hn : IntegrableOn f (Iic 0) := by
    apply Iff.mpr integrableOn_Iic_iff_integrableOn_Iio
    have h' := IntegrableOn.comp_neg_Iio (c := (0:ℝ)) (show IntegrableOn f (Ioi (-0)) from by simpa using hi)
    simpa [f] using h'
  exact (integrableOn_univ.mp (by simpa [Iic_union_Ioi] using hn.union hi))

/-- Gaussian averaging bounds the mass of each interval by its length times
the L¹ norm of the characteristic function. -/
private lemma real_interval_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hφ : Integrable (charFun ν)) (a r : ℝ) (hr : 0 < r) :
    ν.real (Ioc a (a+r)) ≤
      (Real.exp (-(1/2 : ℝ)))⁻¹ * (Real.sqrt (2*Real.pi))⁻¹ * (∫ t, ‖charFun ν t‖) * r := by
  let γ := gaussianReal 0 1
  let g := fun x : ℝ => Real.exp (-((x-a)/r)^2/2)
  let K := fun x t : ℝ => Complex.exp ((((x-a)/r*t : ℝ):ℂ)*Complex.I)
  have mK : Measurable (Function.uncurry K) := by
    unfold K Function.uncurry; fun_prop
  have nK (x t : ℝ) : ‖K x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have iK : Integrable (Function.uncurry K) (ν.prod γ) :=
    (integrable_const (1 : ℝ)).mono' mK.aestronglyMeasurable (ae_of_all _ fun z => (nK z.1 z.2).le)
  have eγ (x : ℝ) : ∫ t, K x t ∂γ = (g x : ℂ) := by
    change (∫ t, Complex.exp ((((x-a)/r*t : ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1) = _
    simp_rw [Complex.ofReal_mul]
    rw [← charFun_apply_real, charFun_gaussianReal]
    unfold g
    push_cast
    simp [neg_div]
  let phase := fun t : ℝ => Complex.exp (((-(t/r*a) : ℝ) : ℂ)*Complex.I)
  have er (t : ℝ) : ∫ x, K x t ∂ν = phase t * charFun ν (t/r) := by
    rw [charFun_apply_real,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [K,phase]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have eg : (↑(∫ x, g x ∂ν) : ℂ) = ∫ t, phase t * charFun ν (t/r) ∂γ := by
    rw [← integral_complex_ofReal]
    simp_rw [← eγ]
    rw [integral_integral_swap iK]
    simp only [er]
  have ig : Integrable g ν := (integrable_const (1 : ℝ)).mono'
    (by unfold g; fun_prop) (ae_of_all _ fun x => by
      dsimp only [g]; rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_one_iff.mpr; nlinarith [sq_nonneg ((x-a)/r)])
  have hg : 0 ≤ ∫ x, g x ∂ν := integral_nonneg fun _ => (Real.exp_pos _).le
  have hlow : Real.exp (-(1/2 : ℝ)) * ν.real (Ioc a (a+r)) ≤ ∫ x, g x ∂ν := by
    have hf (x : ℝ) (hx : x ∈ Ioc a (a+r)) : Real.exp (-(1/2 : ℝ)) ≤ g x := by
      apply Real.exp_le_exp.mpr
      have hp : 0 ≤ (x-a)/r := by exact div_nonneg (sub_nonneg.mpr hx.1.le) hr.le
      have h1 : (x-a)/r ≤ 1 := (div_le_one hr).mpr (by linarith [hx.2])
      nlinarith [mul_self_le_mul_self hp h1]
    have h1 := setIntegral_mono_on (μ := ν) (s := Ioc a (a+r))
      (integrable_const _).integrableOn ig.integrableOn measurableSet_Ioc hf
    apply le_trans _ (h1.trans (setIntegral_le_integral ig (ae_of_all _ fun _ => (Real.exp_pos _).le)))
    simp [mul_comm]
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hub : (∫ x, g x ∂ν) ≤ C * ((∫ t, ‖charFun ν t‖) * r) := by
    rw [← abs_of_nonneg hg,← Real.norm_eq_abs,← Complex.norm_real,eg]
    apply (norm_integral_le_integral_norm _).trans
    have hnorm (t : ℝ) : ‖phase t * charFun ν (t/r)‖ = ‖charFun ν (t/r)‖ := by
      rw [norm_mul,show ‖phase t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
    simp only [hnorm]
    rw [show γ = gaussianReal 0 1 from rfl, integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
    have hpdf (t : ℝ) : gaussianPDFReal 0 1 t ≤ C := by
      dsimp only [gaussianPDFReal,C]
      simp only [NNReal.coe_one,mul_one,sub_zero]
      apply mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
    calc
      _ ≤ ∫ t, C * ‖charFun ν (t/r)‖ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (norm_nonneg _)
        · exact (hφ.norm.comp_div hr.ne').const_mul C
        · exact ae_of_all _ fun t => mul_le_mul_of_nonneg_right (hpdf _) (norm_nonneg _)
      _ = _ := by rw [integral_const_mul,Measure.integral_comp_div (fun y => ‖charFun ν y‖) r,abs_of_pos hr,smul_eq_mul,mul_comm r]
  have h := (le_div_iff₀' (Real.exp_pos (-(1/2:ℝ)))).mpr (hlow.trans hub)
  dsimp only [C] at h
  apply h.trans_eq
  symm
  exact (show (Real.exp (-(1/2:ℝ)))⁻¹ * (Real.sqrt (2*Real.pi))⁻¹ *
    (∫ t, ‖charFun ν t‖) * r = ((Real.sqrt (2*Real.pi))⁻¹ * ((∫ t, ‖charFun ν t‖) * r)) /
    Real.exp (-(1/2:ℝ)) by ring)

/-- A uniform interval bound implies domination by Lebesgue measure. -/
private lemma le_smul_volume_of_interval {ν : Measure ℝ} {C : ℝ≥0} (hC : 0 < C)
    (h : ∀ a b : ℝ, ν (Ioc a b) ≤ (C:ℝ≥0∞) * ENNReal.ofReal (b-a)) :
    ν ≤ (C:ℝ≥0∞) • volume := by
  rw [Real.volume_eq_stieltjes_id]
  apply Measure.toOuterMeasure_le.mp
  change ν.toOuterMeasure ≤ (C:ℝ≥0∞) • OuterMeasure.ofFunction StieltjesFunction.id.length StieltjesFunction.id.length_empty
  rw [OuterMeasure.smul_ofFunction ENNReal.coe_ne_top,OuterMeasure.le_ofFunction]
  intro s
  change ν s ≤ (C:ℝ≥0∞) * StieltjesFunction.id.length s
  rw [StieltjesFunction.length_eq]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hC.ne') ENNReal.coe_ne_top]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => ?_
  apply le_trans (measure_mono (s := s) (t := Ioc a b) ?_) (h a b)
  intro y hy
  exact hs ⟨hy,not_isBot y⟩

/-- The probability measure admits an essentially bounded Lebesgue density,
in the equivalent measure-domination form needed for generator estimates. -/
theorem exists_bounded_density_of_standardStableLaw (h : IsStandardStableLaw α μ) (ha : 0 < α) :
    ∃ C : ℝ≥0, μ ≤ (C:ℝ≥0∞) • volume := by
  let A := (Real.exp (-(1/2 : ℝ)))⁻¹ * (Real.sqrt (2*Real.pi))⁻¹ * (∫ t, ‖charFun μ t‖)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C : ℝ≥0 := ⟨A+1,by positivity⟩
  refine ⟨C,le_smul_volume_of_interval (by exact_mod_cast (show 0 < A+1 by linarith)) ?_⟩
  intro a b
  by_cases hab : a < b
  · have hb := real_interval_bound (integrable_charFun_of_standardStableLaw h ha) a (b-a) (sub_pos.mpr hab)
    rw [show a+(b-a) = b by ring] at hb
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    have hle : μ.real (Ioc a b) ≤ (C:ℝ)*(b-a) := hb.trans
      (mul_le_mul_of_nonneg_right (show A ≤ A+1 by linarith) (sub_nonneg.mpr hab.le))
    calc
      _ ≤ ENNReal.ofReal ((C:ℝ)*(b-a)) := ENNReal.ofReal_le_ofReal hle
      _ = _ := by rw [ENNReal.ofReal_mul' (sub_nonneg.mpr hab.le),ENNReal.ofReal_coe_nnreal]
  · simp [Ioc_eq_empty hab]

end StablePAM
