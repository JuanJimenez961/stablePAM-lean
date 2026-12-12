import StablePAM.Comparison.ComparisonMarks
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Fourier symbol of the compensated positive stable Lévy measure. -/
open MeasureTheory Filter Set Complex
open scoped Topology ENNReal
namespace StablePAM

private noncomputable def lap (a : ℂ) (z : ℝ) := Complex.exp (-a*z)-1+a*z
private noncomputable def lap' (a : ℂ) (z : ℝ) := (z:ℂ)*(1-Complex.exp (-a*z))
private noncomputable def lap'' (a : ℂ) (z : ℝ) := (z:ℂ)^2*Complex.exp (-a*z)

private lemma lap_deriv (a : ℂ) (z : ℝ) : HasDerivAt (fun a => lap a z) (lap' a z) a := by
  unfold lap lap'
  convert (((Complex.hasDerivAt_exp _).comp a ((hasDerivAt_id a).neg.mul_const (z:ℂ))).sub_const 1).add
    ((hasDerivAt_id a).mul_const (z:ℂ)) using 1
  · rfl
  · simp; ring

private lemma lap'_deriv (a : ℂ) (z : ℝ) : HasDerivAt (fun a => lap' a z) (lap'' a z) a := by
  unfold lap' lap''
  convert (((Complex.hasDerivAt_exp _).comp a ((hasDerivAt_id a).neg.mul_const (z:ℂ))).const_sub 1).const_mul
    (z:ℂ) using 1 <;> simp <;> ring

private lemma exp_remainder_norm {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖^2 ∧ ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ∧
    ‖1-Complex.exp w‖ ≤ 2*‖w‖ ∧ ‖1-Complex.exp w‖ ≤ 2 := by
  have h1 : ‖Complex.exp w‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hw
  have hd : ‖Complex.exp w - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [norm_sub_rev 1]
  by_cases h : ‖w‖ ≤ 1
  · have h2 := Complex.norm_exp_sub_one_sub_id_le h
    refine ⟨by nlinarith [sq_nonneg ‖w‖],?_,Complex.norm_exp_sub_one_le h,hd⟩
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg w)]
  · have h' := (norm_sub_le (Complex.exp w-1) w).trans (add_le_add_left hd ‖w‖)
    refine ⟨?_,by linarith,by linarith,hd⟩
    nlinarith [sq_nonneg (‖w‖-1)]

private lemma lap_bounds {a : ℂ} (ha : 0 ≤ a.re) {K z : ℝ} (hK : ‖a‖ ≤ K) (hz : 0 ≤ z) :
    ‖lap a z‖ ≤ 3*(1+K)^2 * (z*min 1 z) ∧ ‖lap' a z‖ ≤ 3*(1+K)^2 * (z*min 1 z) := by
  have hk := (norm_nonneg a).trans hK
  have hn : ‖-a*(z:ℂ)‖ = ‖a‖*z := by simp [norm_mul,abs_of_nonneg hz]
  have hr : (-a*(z:ℂ)).re ≤ 0 := by simp [ha,hz,mul_nonneg]
  obtain ⟨h1,h2,h3,h4⟩ := exp_remainder_norm hr
  rw [hn] at h1 h2 h3
  simp only [neg_mul,sub_neg_eq_add] at h1 h2
  change ‖Complex.exp (-a*z)-1+a*z‖ ≤ _ ∧ ‖(z:ℂ)*(1-Complex.exp (-a*z))‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
  have hn0 := norm_nonneg a
  simp only [neg_mul] at *
  have he : 2 ≤ 3*(1+K)^2 := by nlinarith [sq_nonneg K]
  have her : 2*‖a‖ ≤ 3*(1+K)^2 := by nlinarith [sq_nonneg K]
  have her' : 3*‖a‖ ≤ 3*(1+K)^2 := by nlinarith [sq_nonneg K]
  have her2 : 3*‖a‖^2 ≤ 3*(1+K)^2 := by nlinarith only [sq_le_sq' (by linarith only [hn0,hk] : -(1+K) ≤ ‖a‖) (by linarith only [hK] : ‖a‖ ≤ 1+K)]
  rcases le_total z 1 with h | h
  · rw [min_eq_right h]
    refine ⟨h1.trans ?_,(mul_le_mul_of_nonneg_left h3 hz).trans ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right her2 (sq_nonneg z)]
    · nlinarith only [mul_le_mul_of_nonneg_right her (sq_nonneg z)]
  · rw [min_eq_left h,mul_one]
    refine ⟨h2.trans ?_,(mul_le_mul_of_nonneg_left h4 hz).trans ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right her' hz]
    · linarith only [mul_le_mul_of_nonneg_right he hz]

private lemma measurable_lap (a : ℂ) : Measurable (lap a) := by unfold lap; fun_prop
private lemma measurable_lap' (a : ℂ) : Measurable (lap' a) := by unfold lap'; fun_prop
private lemma measurable_lap'' (a : ℂ) : Measurable (lap'' a) := by unfold lap''; fun_prop

private lemma integrable_lap {α : ℝ} (ha : 1 < α) (ha2 : α < 2) {a : ℂ} (hr : 0 ≤ a.re) :
    Integrable (lap a) (levyMeasure α) ∧ Integrable (lap' a) (levyMeasure α) := by
  have hi := (integrable_mark_min (A := 1) (B := 1) ha ha2 zero_le_one zero_le_one).const_mul
    (3*(1+‖a‖)^2)
  simp only [one_mul] at hi
  exact ⟨hi.mono' (measurable_lap a).aestronglyMeasurable ((ae_pos_levyMeasure α).mono fun z hz =>
    (lap_bounds hr le_rfl hz.le).1),hi.mono' (measurable_lap' a).aestronglyMeasurable
      ((ae_pos_levyMeasure α).mono fun z hz => (lap_bounds hr le_rfl hz.le).2)⟩

private noncomputable def laplaceExponent (α : ℝ) (a : ℂ) := ∫ z, lap a z ∂levyMeasure α
private noncomputable def firstExponent (α : ℝ) (a : ℂ) := ∫ z, lap' a z ∂levyMeasure α

private lemma hasDerivAt_laplaceExponent {α : ℝ} (ha : 1 < α) (ha2 : α < 2) {a : ℂ} (hr : 0 < a.re) :
    HasDerivAt (laplaceExponent α) (firstExponent α a) a := by
  let K := ‖a‖+1
  let U := {w : ℂ | 0 < w.re} ∩ {w | ‖w‖ < K}
  have hU : U ∈ 𝓝 a := inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr)
    ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖a‖ < K by dsimp [K]; linarith))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := levyMeasure α) (F := lap) (F' := lap')
    (bound := fun z => 3*(1+K)^2 * (z*min 1 z)) hU (.of_forall fun w => (measurable_lap w).aestronglyMeasurable)
    (integrable_lap ha ha2 hr.le).1 (measurable_lap' a).aestronglyMeasurable ?_ ?_
    (.of_forall fun z w _ => lap_deriv w z)).2
  · exact (ae_pos_levyMeasure α).mono fun z hz w hw => (lap_bounds hw.1.le hw.2.le hz.le).2
  · simpa only [one_mul] using (integrable_mark_min (A := 1) (B := 1) ha ha2 zero_le_one zero_le_one).const_mul (3*(1+K)^2)

private lemma hasDerivAt_firstExponent_one {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    HasDerivAt (firstExponent α) (∫ z, lap'' 1 z ∂levyMeasure α) 1 := by
  let U := {w : ℂ | 1/2 < w.re}
  have hU : U ∈ 𝓝 (1:ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := levyMeasure α) (F := lap') (F' := lap'')
    (bound := fun z => 2*(z*min 1 z)) hU (.of_forall fun w => (measurable_lap' w).aestronglyMeasurable)
    (integrable_lap ha ha2 (by norm_num : 0 ≤ (1:ℂ).re)).2 (measurable_lap'' 1).aestronglyMeasurable ?_ ?_
    (.of_forall fun z w _ => lap'_deriv w z)).2
  · filter_upwards [ae_pos_levyMeasure α] with z hz
    intro w (hw : 1/2 < w.re)
    simp only [lap'',norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have hpos : 0 ≤ w.re*z := mul_nonneg (by linarith) hz.le
    rcases le_total z 1 with hz1|hz1
    · rw [min_eq_right hz1]
      have he : Real.exp (-w.re*z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hpos])
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg z),sq_nonneg z]
    · rw [min_eq_left hz1,mul_one,neg_mul,Real.exp_neg]
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos (w.re*z))).mpr
      have hex := Real.add_one_le_exp (w.re*z)
      have H := mul_le_mul_of_nonneg_right hw.le hz.le
      nlinarith only [mul_le_mul_of_nonneg_right hex hz.le,mul_le_mul_of_nonneg_right H hz.le,hz]
  · simpa only [one_mul] using (integrable_mark_min (A := 1) (B := 1) ha ha2 zero_le_one zero_le_one).const_mul (2:ℝ)

private lemma laplaceExponent_eq_cpow {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    EqOn (laplaceExponent α) (fun a : ℂ => a^(α:ℂ)*laplaceExponent α 1) {a : ℂ | 0 < a.re} := by
  let U := {a : ℂ | 0 < a.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hleft : AnalyticOnNhd ℂ (laplaceExponent α) U :=
    (show DifferentiableOn ℂ (laplaceExponent α) U from fun w hw =>
      (hasDerivAt_laplaceExponent ha ha2 hw).differentiableAt.differentiableWithinAt).analyticOnNhd hopen
  have hright : AnalyticOnNhd ℂ (fun a : ℂ => a^(α:ℂ)*laplaceExponent α 1) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    exact fun w hw => (((hasDerivAt_id w).cpow_const (Or.inl hw) (c := (α:ℂ))).mul_const
      (laplaceExponent α 1)).differentiableAt.differentiableWithinAt
  apply hleft.eqOn_of_preconnected_of_mem_closure hright (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ U by change 0 < (1:ℂ).re; norm_num)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : ℝ := 1+ε/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hne : c ≠ 1 := by dsimp [c]; linarith
  have hdist : dist (c:ℂ) 1 < ε := by
    rw [dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by dsimp [c]; linarith)]
    dsimp [c]; linarith
  refine ⟨(c:ℂ),⟨?_,by change (c:ℂ) ≠ 1; exact_mod_cast hne⟩,by rwa [dist_comm]⟩
  change laplaceExponent α c = (c:ℂ)^(α:ℂ)*laplaceExponent α 1
  rw [← Complex.ofReal_cpow hc.le]
  have e (z : ℝ) : lap (c:ℂ) z = lap 1 (c*z) := by simp [lap]
  simpa only [laplaceExponent,e,Complex.real_smul] using
    (integral_levy_dilate (zero_lt_one.trans ha).le hc (f := lap 1) (measurable_lap 1).stronglyMeasurable)

private lemma laplaceExponent_at_one {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    laplaceExponent α 1 = ((Real.Gamma (2-α)/(α-1):ℝ):ℂ) := by
  let C := laplaceExponent α 1
  let U := {a : ℂ | 0 < a.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have e (a : ℂ) (h : 0 < a.re) : firstExponent α a = (α:ℂ)*a^((α:ℂ)-1)*C := by
    have he := (laplaceExponent_eq_cpow ha ha2).eventuallyEq_of_mem (hU.mem_nhds h)
    have hd := (hasDerivAt_laplaceExponent ha ha2 h).congr_of_eventuallyEq he.symm
    have hpow := (((hasDerivAt_id a).cpow_const (Or.inl h) (c := (α:ℂ))).mul_const C)
    simpa only [id_eq,mul_one] using hd.unique hpow
  have he : firstExponent α =ᶠ[𝓝 (1:ℂ)] fun a => (α:ℂ)*a^((α:ℂ)-1)*C :=
    Filter.eventually_of_mem (hU.mem_nhds (show (1:ℂ) ∈ U by change 0 < (1:ℂ).re; norm_num)) (fun w hw => e w hw)
  have hsecond := (hasDerivAt_firstExponent_one ha ha2).congr_of_eventuallyEq he.symm
  have hpow := ((((hasDerivAt_id (1:ℂ)).cpow_const (Or.inl (by norm_num)) (c := (α:ℂ)-1)).const_mul
    (α:ℂ)).mul_const C)
  have hd : (∫ z, lap'' 1 z ∂levyMeasure α) = (α:ℂ)*(α-1)*C := by
    simpa only [id_eq,Complex.one_cpow,mul_one] using hsecond.unique hpow
  have hGamma : (∫ z, lap'' 1 z ∂levyMeasure α) = ((α*Real.Gamma (2-α):ℝ):ℂ) := by
    have hdens : Measurable (fun z : ℝ => ENNReal.ofReal (α*z^(-1-α))) := by fun_prop
    rw [levyMeasure,integral_withDensity_eq_integral_toReal_smul hdens (.of_forall fun _ => ENNReal.ofReal_lt_top),
      Real.Gamma_eq_integral (sub_pos.mpr ha2),← integral_const_mul,← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hz' : 0 < z := hz
    have hpow' : z^(-1-α)*z^2 = z^(2-α-1) := by
      rw [← Real.rpow_two,← Real.rpow_add hz']; congr 1; ring
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (zero_lt_one.trans ha).le (Real.rpow_nonneg hz'.le _))]
    simp only [lap'',neg_one_mul,Complex.real_smul,Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_exp,
      ← Complex.ofReal_pow]
    push_cast
    have hpowC : (↑(z^(-1-α)):ℂ)*(z:ℂ)^2 = ↑(z^(2-α-1)) := by exact_mod_cast hpow'
    linear_combination (α:ℂ)*Complex.exp (-(z:ℂ))*hpowC
  rw [hGamma] at hd
  change C = _
  push_cast at hd ⊢
  field_simp [show (α:ℂ) - 1 ≠ 0 by exact_mod_cast (sub_pos.mpr ha).ne']
  apply mul_left_cancel₀ (show (α:ℂ) ≠ 0 by exact_mod_cast (zero_lt_one.trans ha).ne')
  linear_combination -hd

private lemma lap_fourier (u z : ℝ) :
    lap (-((u:ℂ)*Complex.I)) z =
      Complex.exp (((u*z:ℝ):ℂ)*Complex.I) - 1 - ((u*z:ℝ):ℂ)*Complex.I := by
  unfold lap
  push_cast
  rw [neg_neg,show (u:ℂ)*Complex.I*z = (u:ℂ)*z*Complex.I by ring]
  ring

/-- The compensated integrand in the characteristic exponent is absolutely integrable. -/
theorem integrable_stable_jump_char {α : ℝ} (ha : 1 < α) (ha2 : α < 2) (u : ℝ) :
    Integrable (fun z : ℝ => Complex.exp (((u*z:ℝ):ℂ)*Complex.I) - 1 - ((u*z:ℝ):ℂ)*Complex.I)
      (levyMeasure α) := by
  have hr : (-((u:ℂ)*Complex.I)).re = 0 := by simp
  exact (integrable_lap ha ha2 (a := -((u:ℂ)*Complex.I)) hr.ge).1.congr (ae_of_all _ (lap_fourier u))

/-- The Fourier symbol with the positive-jump skewness and compensation convention. -/
theorem integral_stable_jump_char {α : ℝ} (ha : 1 < α) (ha2 : α < 2) (u : ℝ) :
    (∫ z : ℝ, Complex.exp (((u*z:ℝ):ℂ)*Complex.I) - 1 - ((u*z:ℝ):ℂ)*Complex.I ∂levyMeasure α) =
      ((Real.Gamma (2-α)/(α-1):ℝ):ℂ) * (-((u:ℂ)*Complex.I))^(α:ℂ) := by
  let a := -((u:ℂ)*Complex.I)
  have ar : a.re = 0 := by simp [a]
  let seq := fun n : ℕ => a + (((n:ℝ)+1)⁻¹ : ℝ)
  have hp (n : ℕ) : 0 < (seq n).re := by
    change 0 < a.re + (((((n:ℝ)+1)⁻¹:ℝ):ℂ)).re
    rw [ar,zero_add,Complex.ofReal_re]
    positivity
  have ht : Tendsto seq atTop (𝓝 a) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [seq,Function.comp_def,one_div,Complex.ofReal_zero,add_zero] using (tendsto_const_nhds (x := a)).add h
  let K := ‖a‖+1
  have hcont : Tendsto (fun n => laplaceExponent α (seq n)) atTop (𝓝 (laplaceExponent α a)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 3*(1+K)^2*(z*min 1 z))
    · exact .of_forall fun n => (measurable_lap _).aestronglyMeasurable
    · filter_upwards [ht.norm.eventually_lt_const (show ‖a‖ < K by dsimp [K]; linarith)] with n hn
      exact (ae_pos_levyMeasure α).mono fun z hz => (lap_bounds (hp n).le hn.le hz.le).1
    · simpa only [one_mul] using (integrable_mark_min (A := 1) (B := 1) ha ha2 zero_le_one zero_le_one).const_mul (3*(1+K)^2)
    · apply ae_of_all
      intro z
      exact (show Continuous fun a => lap a z by unfold lap; fun_prop).continuousAt.tendsto.comp ht
  have hpow := (Complex.continuousAt_cpow_const_of_re_pos (Or.inl ar.ge)
    (show 0 < (α:ℂ).re from zero_lt_one.trans ha)).tendsto.comp ht
  have he (n : ℕ) : laplaceExponent α (seq n) = (seq n)^(α:ℂ)*laplaceExponent α 1 :=
    laplaceExponent_eq_cpow ha ha2 (show seq n ∈ {a : ℂ | 0 < a.re} from hp n)
  simp_rw [he] at hcont
  have hres := tendsto_nhds_unique hcont (hpow.mul_const (laplaceExponent α 1))
  rw [laplaceExponent_at_one ha ha2] at hres
  rw [mul_comm]
  apply Eq.trans _ hres
  apply integral_congr_ae
  apply ae_of_all
  intro z
  exact (lap_fourier u z).symm

end StablePAM
