import StablePAM.Comparison.ComparisonMarks
import StablePAM.Comparison.ComparisonTime

/-! Absolute, interpolated, and one-sided estimates for the compensated Taylor term. -/
open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace StablePAM

theorem abs_jumpRemainder_linear {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    |jumpRemainder f x c| ≤ 2*c := by
  have h := hf.dist_le_mul (x+c) x
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hc] at h
  have hder : |deriv f x| ≤ 1 := norm_deriv_le_of_lipschitz hf
  have H := abs_sub (f (x+c)-f x) (c*deriv f x)
  rw [abs_mul,abs_of_nonneg hc] at H
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hder hc])

theorem abs_jumpRemainder_quadratic {f : ℝ → ℝ} (hd : Differentiable ℝ f) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv f)) (x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    |jumpRemainder f x c| ≤ L*c^2/2 := by
  let g := fun u : ℝ => f (x+u)-u*deriv f x
  let D := fun u : ℝ => deriv f (x+u)-deriv f x
  have h (u : ℝ) : HasDerivAt g (D u) u := by
    simpa only [g,D,one_mul,mul_one,Function.comp_def,Pi.sub_apply,id_eq] using! (((hd (x+u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add x)).sub
      ((hasDerivAt_id u).mul_const (deriv f x)))
  have hD : Continuous D := (hL.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c) (fun u _ => h u) (hD.intervalIntegrable _ _)
  have hr : jumpRemainder f x c = ∫ u in 0..c, D u := by rw [he]; simp [g,jumpRemainder]; ring
  rw [hr]
  calc
    _ ≤ ∫ u in 0..c, |D u| := intervalIntegral.abs_integral_le_integral_abs hc
    _ ≤ ∫ u in 0..c, (L:ℝ)*u := by
      apply intervalIntegral.integral_mono_on hc (hD.abs.intervalIntegrable _ _) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      intro u hu
      simpa [D,Real.dist_eq,abs_of_nonneg hu.1] using hL.dist_le_mul (x+u) x
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; ring

private lemma interpolate_min {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    min a b ≤ a^θ*b^(1-θ) := by
  let m := min a b
  have hm : 0 ≤ m := le_min ha hb
  calc
    m = m^θ*m^(1-θ) := by rw [← Real.rpow_add_of_nonneg hm hθ (sub_nonneg.mpr hθ')]; simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) hθ)
      (Real.rpow_le_rpow hm (min_le_right _ _) (sub_nonneg.mpr hθ')) (Real.rpow_nonneg hm _) (Real.rpow_nonneg ha _)

/-- Interpolating the quadratic and linear bounds covers every 1≤p≤2. -/
theorem abs_jumpRemainder_power {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hd : Differentiable ℝ f)
    {L : ℝ≥0} (hL : LipschitzWith L (deriv f)) (x : ℝ) {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    |jumpRemainder f x c| ≤ ((L:ℝ)/2)^(p-1)*2^(2-p)*c^p := by
  have H := (le_min (abs_jumpRemainder_quadratic hd hL x hc) (abs_jumpRemainder_linear hf x hc)).trans
    (interpolate_min (by positivity) (by positivity) (θ := p-1) (by linarith) (by linarith))
  rw [show 1-(p-1)=2-p by ring, show (L:ℝ)*c^2/2 = ((L:ℝ)/2)*c^2 by ring,
    Real.mul_rpow (by positivity) (sq_nonneg _),Real.mul_rpow (by norm_num) hc,
    ← Real.rpow_two c, ← Real.rpow_mul hc] at H
  calc
    _ ≤ _ := H
    _ = ((L:ℝ)/2)^(p-1)*2^(2-p)*(c^(2*(p-1))*c^(2-p)) := by ring
    _ = _ := by rw [← Real.rpow_add_of_nonneg hc (by linarith) (by linarith),show 2*(p-1)+(2-p)=p by ring]

/-- Small-mark and large-mark bounds before averaging over the solution. -/
theorem jumpRemainder_cutoff_bounds {α a b p c : ℝ} (ha : 1 < α) (hp : α < p) (hp2 : p ≤ 2)
    (hsmall : 0 < a) (hlarge : 0 < b) (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hd : Differentiable ℝ f) {L : ℝ≥0} (hL : LipschitzWith L (deriv f)) (x : ℝ) :
    (∫⁻ z in Ioc 0 a, ENNReal.ofReal |jumpRemainder f x (c*z)| ∂levyMeasure α) ≤
      ENNReal.ofReal ((((L:ℝ)/2)^(p-1)*2^(2-p)*c^p)*(α/(p-α)*a^(p-α))) ∧
    (∫⁻ z in Ioi b, ENNReal.ofReal |jumpRemainder f x (c*z)| ∂levyMeasure α) ≤
      ENNReal.ofReal ((2*c)*(α/(α-1)*b^(1-α))) := by
  constructor
  · rw [ENNReal.ofReal_mul (by positivity),← lintegral_levy_small_power (zero_lt_one.trans ha).le hp hsmall,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioc
    intro z hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    have H := abs_jumpRemainder_power hf hd hL x (mul_nonneg hc hz.1.le) (ha.trans hp).le hp2
    rw [Real.mul_rpow hc hz.1.le] at H
    exact ENNReal.ofReal_le_ofReal (by linarith only [H])
  · rw [ENNReal.ofReal_mul (by positivity),← lintegral_levy_large_one ha hlarge,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioi
    intro z hz
    rw [← ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact ENNReal.ofReal_le_ofReal (abs_jumpRemainder_linear hf x (mul_nonneg hc (hlarge.trans hz).le))

/-- The untruncated compensated jump has finite absolute integral at every amplitude,
including zero. The majorant keeps quadratic cancellation at small marks. -/
theorem integrable_jumpRemainder {α c : ℝ} (ha : 1 < α) (ha2 : α < 2) (hc : 0 ≤ c)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hd : Differentiable ℝ f) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv f)) (x : ℝ) :
    Integrable (fun z => jumpRemainder f x (c*z)) (levyMeasure α) := by
  let A := 2*c
  let B := (L:ℝ)*c^2/2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply (integrable_mark_min ha ha2 hA hB).mono'
  · unfold jumpRemainder
    exact (((hf.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).sub
      ((continuous_const.mul continuous_id).mul continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_pos_levyMeasure α] with z hz
    rw [Real.norm_eq_abs,mul_min_of_nonneg _ _ hz.le]
    exact le_min (by simpa [A,mul_comm,mul_left_comm,mul_assoc] using abs_jumpRemainder_linear hf x (mul_nonneg hc hz.le))
      (by have h := abs_jumpRemainder_quadratic hd hL x (mul_nonneg hc hz.le); dsimp only [B]; linarith only [h])

end StablePAM
