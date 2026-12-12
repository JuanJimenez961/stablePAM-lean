import StablePAM.Moments.KernelMoment

/-! A finite-horizon exponential envelope for heat-kernel iteration against a
polynomial spatial weight. The time-dependent exponential rate absorbs the weight. -/
open Filter MeasureTheory ProbabilityTheory Real ENNReal Set
namespace StablePAM
variable {d : ℕ}

private lemma norm_sq_le_coords (y v : Fin d → ℝ) :
    ‖y-v‖ ^ 2 ≤ ∑ i, (y i-v i)^2 := by
  have hn : 0 ≤ ∑ i, (y i-v i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h : ‖y-v‖ ≤ √(∑ i, (y i-v i)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have hle := Finset.single_le_sum (f := fun j => (y j-v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt hn,sq_abs (y i-v i),Real.sqrt_nonneg (∑ j, (y j-v j)^2)]
  nlinarith [sq_nonneg (‖y-v‖ - √(∑ i,(y i-v i)^2)),Real.sq_sqrt hn,
    mul_self_le_mul_self (norm_nonneg _) h]

/-- Absorb a linear exponential tilt by doubling the Gaussian variance. -/
private lemma heat_mul_exp_norm_le {τ T h : ℝ} (hτ : 0 < τ) (hT : τ ≤ T) (y v : Fin d → ℝ) :
    heat τ y v * ENNReal.ofReal (exp (h*‖y-v‖)) ≤
      ENNReal.ofReal ((2:ℝ)^d * exp (T*h^2)) * heat (2*τ) y v := by
  rw [heat_eq,heat_eq,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let E := ∑ i, (y i-v i)^2
  have hE : ‖y-v‖^2 ≤ E := norm_sq_le_coords y v
  have hquad : h*‖y-v‖ - E/(4*τ) ≤ T*h^2 := by
    have hsquare := sq_nonneg (‖y-v‖-2*τ*h)
    have hτh := mul_le_mul_of_nonneg_right hT (sq_nonneg h)
    have h' : (h*‖y-v‖-τ*h^2)*(4*τ) ≤ E := by nlinarith only [hsquare,hE]
    have h'' := (le_div_iff₀ (by positivity : 0 < 4*τ)).mpr h'
    linarith
  have hpow : (√(2*π*τ))⁻¹ ^ d ≤ (2:ℝ)^d * (√(2*π*(2*τ)))⁻¹ ^ d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hx := Real.sq_sqrt (by positivity : 0 ≤ 2*π*τ)
    have hy := Real.sq_sqrt (by positivity : 0 ≤ 2*π*(2*τ))
    nlinarith [Real.sqrt_nonneg (2*π*τ),Real.sqrt_nonneg (2*π*(2*τ)),Real.pi_pos,
      mul_pos Real.pi_pos hτ]
  change _ * exp (-E/(2*τ)) * _ ≤ _ * (_ * exp (-E/(2*(2*τ))))
  rw [mul_assoc,← Real.exp_add]
  calc
    _ ≤ ((2:ℝ)^d * (√(2*π*(2*τ)))⁻¹^d) * exp (T*h^2 + -E/(2*(2*τ))) := by
      apply mul_le_mul hpow _ (exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [hquad,show -E/(2*τ) = -E/(4*τ)-E/(4*τ) by ring,
        show -E/(2*(2*τ)) = -E/(4*τ) by ring]
    _ = _ := by rw [Real.exp_add]; ring

/-- Envelope at point y and time s. -/
noncomputable def spatialEnvelope (x : Fin d → ℝ) (A : ℝ) (q : ℝ × (Fin d → ℝ)) :=
  ENNReal.ofReal (2*exp ((A+‖q.2-x‖)*q.1))

private lemma polynomial_shift {η : ℝ} (hη : 0 ≤ η) (x y v : Fin d → ℝ) :
    (1+‖v-x‖)^η ≤ (1+‖y-x‖)^η * exp (η*‖y-v‖) := by
  have hn : ‖v-x‖ ≤ ‖y-v‖+‖y-x‖ := by simpa only [dist_eq_norm,norm_sub_rev v y] using dist_triangle v y x
  have hu : 1+‖v-x‖ ≤ (1+‖y-x‖)*exp ‖y-v‖ := by
    nlinarith [Real.add_one_le_exp ‖y-v‖,mul_le_mul_of_nonneg_left (Real.add_one_le_exp ‖y-v‖)
      (norm_nonneg (y-x)),mul_nonneg (norm_nonneg (y-x)) (norm_nonneg (y-v))]
  apply (Real.rpow_le_rpow (by positivity) hu hη).trans_eq
  rw [Real.mul_rpow (by positivity) (exp_pos _).le,← Real.exp_mul,mul_comm ‖y-v‖]

private lemma envelope_space_bound {η r T A s τ : ℝ} (hη : 0 ≤ η) (hr : 1 ≤ r)
    (hs : 0 ≤ s) (hsT : s ≤ T) (hτ : 0 < τ) (hτT : τ ≤ T) (x y : Fin d → ℝ) :
    (∫⁻ v, ENNReal.ofReal ((1+‖v-x‖)^η) *
      (heat τ y v^r * spatialEnvelope x A (s,v))) ≤
    ENNReal.ofReal ((2:ℝ)^d * exp (T*(η+T)^2) * (1+‖y-x‖)^η) *
      (ENNReal.ofReal (τ^(-((d:ℝ)*(r-1)/2))) * ENNReal.ofReal (2*exp ((A+‖y-x‖)*s))) := by
  let D := ENNReal.ofReal ((1+‖y-x‖)^η)
  let J := ENNReal.ofReal (τ^(-((d:ℝ)*(r-1)/2)))
  let B := spatialEnvelope x A (s,y)
  let C := ENNReal.ofReal ((2:ℝ)^d * exp (T*(η+T)^2))
  have hreal (v : Fin d → ℝ) :
      (1+‖v-x‖)^η * (2*exp ((A+‖v-x‖)*s)) ≤
        ((1+‖y-x‖)^η * (2*exp ((A+‖y-x‖)*s))) * exp ((η+T)*‖y-v‖) := by
    have hnorm : ‖v-x‖ ≤ ‖y-v‖+‖y-x‖ := by simpa only [dist_eq_norm,norm_sub_rev v y] using dist_triangle v y x
    have he : (A+‖v-x‖)*s ≤ (A+‖y-x‖)*s+T*‖y-v‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hnorm hs,mul_le_mul_of_nonneg_right hsT (norm_nonneg (y-v))]
    apply (mul_le_mul (polynomial_shift hη x y v) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (by norm_num : 0 ≤ (2:ℝ))) (by positivity) (by positivity)).trans_eq
    simp only [add_mul,Real.exp_add]; ring
  have hp (v : Fin d → ℝ) : heat τ y v^r ≤ J * heat τ y v := by
    calc
      _ = heat τ y v^(r-1) * heat τ y v := by
        simpa only [show 1+(r-1)=r by ring,mul_comm] using (mul_rpow_self (heat τ y v) (sub_nonneg.mpr hr)).symm
      _ ≤ _ := mul_le_mul' (heat_rpow_le (sub_nonneg.mpr hr) hτ y v) le_rfl
  have henv (v : Fin d → ℝ) : ENNReal.ofReal ((1+‖v-x‖)^η) * spatialEnvelope x A (s,v) ≤
      (D*B) * ENNReal.ofReal (exp ((η+T)*‖y-v‖)) := by
    have h := ENNReal.ofReal_le_ofReal (hreal v)
    simpa only [D,B,spatialEnvelope,ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ 1+‖v-x‖) η),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ 1+‖y-x‖) η),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1+‖y-x‖)^η * (2*exp ((A+‖y-x‖)*s)))] using h
  calc
    _ ≤ ∫⁻ v, (C*D*(J*B)) * heat (2*τ) y v := by
      apply lintegral_mono; intro v
      calc
        _ = heat τ y v^r * (ENNReal.ofReal ((1+‖v-x‖)^η)*spatialEnvelope x A (s,v)) := by ring
        _ ≤ (J*heat τ y v) * ((D*B)*ENNReal.ofReal (exp ((η+T)*‖y-v‖))) := mul_le_mul' (hp v) (henv v)
        _ = (J*D*B) * (heat τ y v * ENNReal.ofReal (exp ((η+T)*‖y-v‖))) := by ring
        _ ≤ _ := (mul_le_mul' le_rfl (heat_mul_exp_norm_le hτ hτT y v)).trans_eq (by dsimp only [C]; ring)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by dsimp [C,D,J,B,spatialEnvelope]; finiteness),
        heat_lintegral_eq_one (by positivity),mul_one,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^d * exp (T*(η+T)^2))]
      rfl

private lemma envelope_convolution {η r T A : ℝ} (hη : 0 ≤ η) (hr : 1 ≤ r)
    (hθ : (d:ℝ)*(r-1)/2 < 1) (hA : 0 < A) (x : Fin d → ℝ)
    (q : ℝ × (Fin d → ℝ)) (hT : q.1 ≤ T) :
    let θ := (d:ℝ)*(r-1)/2
    let Y := ‖q.2-x‖
    let C := (2:ℝ)^d * exp (T*(η+T)^2)
    (∫⁻ s in Ioo 0 q.1, ∫⁻ v, ENNReal.ofReal ((1+‖v-x‖)^η) *
        (heat (q.1-s) q.2 v^r * spatialEnvelope x A (s,v))) ≤
      ENNReal.ofReal (C * (1+Y)^η * ((1/(A+Y))^(1-θ) * Real.Gamma (1-θ))) *
        spatialEnvelope x A q := by
  dsimp only
  let Y := ‖q.2-x‖
  let C := (2:ℝ)^d * exp (T*(η+T)^2)
  let θ := (d:ℝ)*(r-1)/2
  have hY : 0 ≤ Y := norm_nonneg _
  have hRate : 0 < A+Y := by linarith
  have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hθ)
  apply (setLIntegral_mono' measurableSet_Ioo (fun s hs => envelope_space_bound hη hr hs.1.le
    (hs.2.le.trans hT) (sub_pos.mpr hs.2) (by linarith [hs.1] : q.1-s ≤ T) x q.2)).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl (lintegral_Ioo_rpow_mul_exp_le hθ hRate q.1)).trans_eq
  change ENNReal.ofReal (C*(1+Y)^η) * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
  unfold spatialEnvelope
  rw [← ENNReal.ofReal_mul (by dsimp [C,θ,Y] at *; positivity)]
  congr 1; dsimp [C,Y,θ]; ring

/-- Every finite positive rate in the envelope is integrable against the terminal heat kernel. -/
theorem spatialEnvelope_integral_lt_top {r T A : ℝ} (hr : 1 ≤ r)
    (hθ : (d:ℝ)*(r-1)/2 < 1) (hA : 0 < A) (x : Fin d → ℝ) :
    (∫⁻ s in Ioo 0 T, ∫⁻ v, heat (T-s) x v^r * spatialEnvelope x A (s,v)) < ∞ := by
  have h := envelope_convolution (η := 0) le_rfl hr hθ hA x (T,x) le_rfl
  simp only [Real.rpow_zero,ENNReal.ofReal_one,one_mul] at h
  exact h.trans_lt (by unfold spatialEnvelope; finiteness)

/-- The envelope dominates its convolution, and is integrable against the terminal
heat kernel to the power r. The strict gap η < 1-d(r-1)/2 absorbs the mark growth. -/
theorem exists_spatial_envelope {η r T k : ℝ} (hη : 0 ≤ η) (hr : 1 ≤ r)
    (hgap : η < 1-(d:ℝ)*(r-1)/2) (hk : 0 ≤ k) (x : Fin d → ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ T →
        1 + ENNReal.ofReal k * (∫⁻ s in Ioo 0 q.1, ∫⁻ v, ENNReal.ofReal ((1+‖v-x‖)^η) *
          (heat (q.1-s) q.2 v^r * spatialEnvelope x A (s,v))) ≤ spatialEnvelope x A q) ∧
      (∫⁻ s in Ioo 0 T, ∫⁻ v, heat (T-s) x v^r * spatialEnvelope x A (s,v)) < ∞ := by
  let θ := (d:ℝ)*(r-1)/2
  let C := (2:ℝ)^d * exp (T*(η+T)^2)
  let H := k*C*Real.Gamma (1-θ)
  have hθ : θ < 1 := by dsimp [θ]; linarith
  have hε : 0 < 1-θ-η := by dsimp [θ]; linarith
  have hH : 0 ≤ H := by dsimp [H,C]; positivity [Real.Gamma_pos_of_pos (sub_pos.mpr hθ)]
  have hlim := (tendsto_rpow_neg_atTop hε).const_mul H
  rw [mul_zero] at hlim
  obtain ⟨A,hA,hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))).exists
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨A,hA,?_,?_⟩
  · intro q hq ht
    let Y := ‖q.2-x‖
    have hY : 0 ≤ Y := norm_nonneg _
    have hRate : 0 < A+Y := by linarith
    have hpow : (1+Y)^η * (1/(A+Y))^(1-θ) ≤ A^(-(1-θ-η)) := by
      rw [one_div, Real.inv_rpow hRate.le,← Real.rpow_neg hRate.le]
      apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (show 1+Y ≤ A+Y by linarith) hη) (Real.rpow_nonneg hRate.le _)).trans
      rw [← Real.rpow_add hRate,show η + -(1-θ) = -(1-θ-η) by ring]
      exact Real.rpow_le_rpow_of_nonpos hA0 (by linarith) (neg_nonpos.mpr hε.le)
    have hs : k * (C*(1+Y)^η * ((1/(A+Y))^(1-θ) * Real.Gamma (1-θ))) ≤ 1/2 := by
      calc
        _ = H * ((1+Y)^η * (1/(A+Y))^(1-θ)) := by dsimp [H]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpow hH).trans hsmall.le
    let B := spatialEnvelope x A q
    have h2 : (2:ℝ≥0∞) ≤ B := by
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
      apply ENNReal.ofReal_le_ofReal
      have := Real.one_le_exp (mul_nonneg hRate.le hq)
      change 2 ≤ 2*exp ((A+Y)*q.1)
      linarith
    have hhalf : (1:ℝ≥0∞) ≤ 2⁻¹*B := by
      apply le_trans _ (mul_le_mul' (le_rfl (a := (2:ℝ≥0∞)⁻¹)) h2)
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    apply (add_le_add le_rfl (mul_le_mul' le_rfl (envelope_convolution hη hr hθ hA0 x q ht))).trans
    rw [← mul_assoc,← ENNReal.ofReal_mul hk]
    have hs' : ENNReal.ofReal (k * (C*(1+Y)^η * ((1/(A+Y))^(1-θ) * Real.Gamma (1-θ)))) ≤ (2:ℝ≥0∞)⁻¹ := by
      simpa using ENNReal.ofReal_le_ofReal hs
    apply (add_le_add hhalf (mul_le_mul' hs' (le_rfl (a := B)))).trans_eq
    rw [← add_mul,← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  · exact spatialEnvelope_integral_lt_top hr hθ hA0 x

end StablePAM
