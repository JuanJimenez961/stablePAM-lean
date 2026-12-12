import StablePAM.Noise.StableDensityFourier
import StablePAM.Noise.StableFractionalMoment
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The spatial derivative of the actual standard stable density is in L¹. -/
open MeasureTheory Set Filter
namespace StablePAM

theorem stableDensity_integrable_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => stableDensity μ x * g x) := by
  rw [withDensity_stableDensity hμ ha] at hg
  have h := (integrable_withDensity_iff_integrable_smul' (stableDensity_continuous hμ (zero_lt_one.trans ha)).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hg
  simpa only [ENNReal.toReal_ofReal (stableDensity_nonneg hμ ha _),smul_eq_mul] using h

theorem integrable_sqrt_stableDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) : Integrable (fun x => Real.sqrt (stableDensity μ x)) := by
  let p := (1+α)/2
  have hp : 1 < p := by dsimp [p]; linarith
  have hpα : p < α := by dsimp [p]; linarith
  have hp0 := zero_lt_one.trans hp
  let w := fun x : ℝ => (1+|x|)^p
  have hw (x : ℝ) : 0 < w x := Real.rpow_pos_of_pos (by positivity) _
  have hw' : Integrable (fun x : ℝ => (w x)⁻¹) := by
    have h := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := p) (by simpa using hp)
    apply h.congr (ae_of_all _ fun x => ?_)
    exact Real.rpow_neg (by positivity : 0 ≤ 1+|x|) p
  have hwμ : Integrable w μ := by
    have hi := ((integrable_const (1:ℝ) (μ := μ)).add (integrable_abs_rpow_of_standardStableLaw hμ hp0 hpα)).const_mul ((2:ℝ)^p)
    apply hi.mono' (by unfold w; fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (hw x).le]
    change (1+|x|)^p ≤ (2:ℝ)^p*(1+|x|^p)
    by_cases h : |x| ≤ 1
    · apply le_trans (Real.rpow_le_rpow (by positivity) (by linarith : 1+|x| ≤ 2) hp0.le)
      exact le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg (abs_nonneg x) p])
    · apply le_trans (Real.rpow_le_rpow (by positivity) (by linarith : 1+|x| ≤ 2*|x|) hp0.le)
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρ := stableDensity_integrable_mul hμ ha hwμ
  apply (hρ.add hw').mono' ((stableDensity_continuous hμ (zero_lt_one.trans ha)).sqrt.aestronglyMeasurable)
  apply ae_of_all
  intro x
  let a := Real.sqrt (stableDensity μ x)
  have e : a^2 = stableDensity μ x := Real.sq_sqrt (stableDensity_nonneg hμ ha x)
  change ‖a‖ ≤ stableDensity μ x*w x+(w x)⁻¹
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg a0]
  calc
    a ≤ a^2*w x+(w x)⁻¹ := by
      apply (le_of_mul_le_mul_right _ (hw x))
      rw [add_mul,inv_mul_cancel₀ (hw x).ne']
      nlinarith [sq_nonneg (a*w x-1),mul_nonneg a0 (hw x).le]
    _ = _ := by rw [e]

/-- A nonnegative function with derivative of Lipschitz constant K satisfies the Glaeser estimate.
The universal factor two here is sufficient for absolute integrability. -/
private lemma gradient_le_sqrt_of_nonneg {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (hd : Differentiable ℝ f)
    {K : ℝ} (hK : 0 < K) (hLip : ∀ x y, |deriv f x-deriv f y| ≤ K*|x-y|) (x : ℝ) :
    |deriv f x| ≤ 2*Real.sqrt K*Real.sqrt (f x) := by
  let a := deriv f x
  have tay (h : ℝ) : f (x+h) ≤ f x+a*h+K*h^2 := by
    let F := fun t : ℝ => f (x+t*h)
    let D := fun t : ℝ => deriv f (x+t*h)*h
    have H (t : ℝ) : HasDerivAt F (D t) t := by
      simpa [F,D,Function.comp_def] using (hd (x+t*h)).hasDerivAt.comp t (((hasDerivAt_id t).mul_const h).const_add x)
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one (fun t _ => (H t).continuousAt.continuousWithinAt) (fun t _ => H t)
    simp only [F,D,zero_mul,one_mul,add_zero,sub_zero,div_one] at e
    have hdiff := hLip (x+t*h) x
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht.1] at hdiff
    have h1 : |(deriv f (x+t*h)-a)*h| ≤ K*h^2 := by
      rw [abs_mul]
      calc
        _ ≤ (K*(1*|h|))*|h| := mul_le_mul_of_nonneg_right (hdiff.trans (by gcongr; exact ht.2.le)) (abs_nonneg _)
        _ = _ := by rw [one_mul,mul_assoc,abs_mul_abs_self]; ring
    linarith only [(abs_le.mp h1).2,e]
  let h := -a/(2*K)
  have eqn : a*h+K*h^2 = -a^2/(4*K) := by dsimp [h]; field_simp; ring
  have e := tay h
  rw [add_assoc,eqn,neg_div] at e
  have bound : a^2 ≤ 4*K*f x := by
    have hdiv : a^2/(4*K) ≤ f x := by linarith [hn (x+h)]
    exact (div_le_iff₀ (by positivity)).mp hdiv |>.trans_eq (by ring)
  have hk := Real.sq_sqrt hK.le
  have hf := Real.sq_sqrt (hn x)
  have h2 : |a|^2 ≤ (2*Real.sqrt K*Real.sqrt (f x))^2 := by rw [sq_abs,mul_pow,mul_pow,hk,hf]; linarith
  exact (sq_le_sq₀ (abs_nonneg a) (by positivity)).mp h2

theorem integrable_deriv_stableDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) : Integrable (deriv (stableDensity μ)) := by
  let p := stableDensity μ
  let A := (2*absoluteFourierConstant)⁻¹
  let B := ∫ u in Ioi 0, u^2*Real.exp (-u^α)
  let K := 1+A*B
  have hA : 0 ≤ A := by dsimp [A]; positivity [absoluteFourierConstant_pos]
  have hB : 0 ≤ B := integral_nonneg (fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hK : 0 < K := by dsimp [K]; positivity
  have ha0 := zero_lt_one.trans ha
  have dp (x : ℝ) : HasDerivAt p (-A*(stableDensityJet μ 1 (-x)).re) x := stableDensity_hasDerivAt hμ ha0 x
  have d2 (x : ℝ) : HasDerivAt (deriv p) (A*(stableDensityJet μ 2 (-x)).re) x := by
    have H := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-x) (stableDensityJet_derivative hμ ha0 1 (-x))).comp x (hasDerivAt_neg x)).const_mul (-A)
    have H' := H.congr_of_eventuallyEq (f₁ := deriv p) (Eventually.of_forall fun y => (dp y).deriv)
    apply H'.congr_deriv
    dsimp; ring
  let k : NNReal := ⟨K,hK.le⟩
  have L : LipschitzWith k (deriv p) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun y => (d2 y).differentiableAt)
    intro y
    change ‖deriv (deriv p) y‖ ≤ K
    rw [(d2 y).deriv,Real.norm_eq_abs,abs_mul,abs_of_nonneg hA]
    have e := (Complex.abs_re_le_norm _).trans (stableDensityJet_bound hμ 2 (-y))
    exact (mul_le_mul_of_nonneg_left e hA).trans (by dsimp [K,B]; linarith)
  apply ((integrable_sqrt_stableDensity hμ ha).const_mul (2*Real.sqrt K)).mono' (measurable_deriv _).aestronglyMeasurable
  exact ae_of_all _ (fun x => gradient_le_sqrt_of_nonneg (stableDensity_nonneg hμ ha) (fun x => (dp x).differentiableAt) hK (fun x y => L.dist_le_mul x y) x)

end StablePAM
