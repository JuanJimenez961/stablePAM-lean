import StablePAM.Blocks.FullThinSet
import StablePAM.Corollaries.SpatialMean

/-! Cube specialization of the thin-set bound and the spatial law of large numbers rate. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM
open WindowFubini

/-- Quantitative spatial `L¹` law of large numbers. The constant is uniform over
couplings in `[0,1]`, noise realizations satisfying Mecke, and radii `R ≥ exp 1`. -/
theorem spatialMean_L1_rate {d : ℕ} {α q t : ℝ} (ha : 1 < α) (ha2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hq : 1 < q) (hqa : q < α) :
    ∃ C ≥ (0:ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → ∀ R ≥ Real.exp 1,
      (∫ ω, |spatialMean α β R t (N ω)-1| ∂P) ≤ C*R^(-((d:ℝ)*(1-1/q)))*(Real.log R)^(((d:ℝ)*(1-1/q))/2) := by
  let κ := (d:ℝ)*(1-1/q)
  let a := 2*t*((d:ℝ)+1)
  let K := (2:ℝ)^(1/q)*3^κ*(1+momentConst d α q t)^(1/q)
  have hq0 : 0 < q := by linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity [sub_nonneg.mpr ((div_le_one hq0).mpr hq.le)]
  have hκd : κ ≤ (d:ℝ)+1 := by dsimp [κ]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (one_div_nonneg.mpr hq0.le)]
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hK : 0 ≤ K := by dsimp [K,momentConst]; positivity
  refine ⟨4*(d:ℝ) + K*a^(κ/2),by positivity,?_⟩
  intro Ω _ P _ N _ hN β hb hb1 R hR
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  have hR1 : 1 ≤ R := ((Real.one_le_exp_iff).mpr (by norm_num : (0:ℝ) ≤ 1)).trans hR
  have hl : 1 ≤ Real.log R := (Real.le_log_iff_exp_le hR0).mpr hR
  let L := Real.sqrt (a*Real.log R)
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos ha0 (by linarith))
  let E := Icc (fun _ : Fin d => -R) (fun _ => R)
  let v := (2*R)^d
  have hv : 0 < v := by dsimp [v]; positivity
  have hmass : volume.real E = v := by
    change (volume (Icc _ _)).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith)]
    simp [v,show R- -R = 2*R by ring]
  have hbox : (boxMeasure d R).real univ = v := (measureReal_restrict_apply_univ E).trans hmass
  have H := full_thin_set_bound (E := E) (g := fun _ => (1:ℝ)) hN ha ha2 hd hb hb1 ht hL hq hqa measurableSet_Icc isCompact_Icc.isBounded measurable_const zero_le_one (by simp)
  have H' : (∫ ω, |∫ x in E, uStar α β (N ω) (t,x)-1| ∂P) ≤
      4*(d:ℝ)*Real.exp (-(L^2)/(2*t))*v + K*L^κ*v^(1/q) := by
    simpa only [abs_one,one_mul,setIntegral_const,smul_eq_mul,mul_one,hmass,K,κ] using H
  have he : Real.exp (-(L^2)/(2*t)) = R^(-((d:ℝ)+1)) := by
    rw [Real.rpow_def_of_pos hR0]; congr 1
    rw [show L^2 = a*Real.log R from Real.sq_sqrt (mul_nonneg ha0.le (by linarith))]
    dsimp [a]; field_simp
  have hLpow : L^κ = a^(κ/2)*(Real.log R)^(κ/2) := by
    rw [show L=(a*Real.log R)^(1/2:ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_mul (mul_nonneg ha0.le (by linarith)), show (1/2:ℝ)*κ = κ/2 by ring, Real.mul_rpow ha0.le (by linarith)]
  have hvpow : v⁻¹ * v^(1/q) ≤ R^(-κ) := by
    rw [← Real.rpow_neg_one v, ←Real.rpow_add hv, show -1+1/q= -(1-1/q) by ring]
    change (((2*R)^d:ℝ))^(-(1-1/q)) ≤ _
    rw [← Real.rpow_natCast_mul (by positivity), show (d:ℝ)*(-(1-1/q)) = -κ by dsimp [κ]; ring, Real.mul_rpow (by norm_num) hR0.le]
    have hh : (2:ℝ)^(-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hκ)
    exact (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hR0.le _)).trans_eq (one_mul _)
  have hmean : (∫ ω, |spatialMean α β R t (N ω)-1| ∂P) = v⁻¹*(∫ ω, |∫ x in E, uStar α β (N ω) (t,x)-1| ∂P) := by
    rw [←integral_const_mul]; apply integral_congr_ae
    filter_upwards [(spatial_field_integrable hN ha ha2 hd hb ht.le R).prod_left_ae] with ω hw
    have hxi : Integrable (fun x => uStar α β (N ω) (t,x)) (boxMeasure d R) := hw
    change |v⁻¹*(∫ x, uStar α β (N ω) (t,x) ∂boxMeasure d R)-1| = v⁻¹*|∫ x, uStar α β (N ω) (t,x)-1 ∂boxMeasure d R|
    rw [integral_sub hxi (integrable_const _),integral_const,hbox,smul_eq_mul,mul_one, ← abs_of_nonneg (inv_nonneg.mpr hv.le),← abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le)]
    congr 1; field_simp
  rw [hmean]
  apply (mul_le_mul_of_nonneg_left H' (inv_nonneg.mpr hv.le)).trans
  rw [he,hLpow]
  have htail := Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg hκd)
  have hlog : 1 ≤ (Real.log R)^(κ/2) := Real.one_le_rpow hl (by positivity)
  change v⁻¹*(4*(d:ℝ)*R^(-((d:ℝ)+1))*v+K*(a^(κ/2)*(Real.log R)^(κ/2))*v^(1/q)) ≤ _
  calc
    _ = 4*(d:ℝ)*R^(-((d:ℝ)+1)) + K*a^(κ/2)*(Real.log R)^(κ/2)*(v⁻¹*v^(1/q))  := by field_simp
    _ ≤ 4*(d:ℝ)*(R^(-κ)*(Real.log R)^(κ/2)) + K*a^(κ/2)*(Real.log R)^(κ/2)*R^(-κ) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (htail.trans (le_mul_of_one_le_right (Real.rpow_nonneg hR0.le _) hlog)) (by positivity)) (mul_le_mul_of_nonneg_left hvpow (by positivity))
    _ = _ := by change _ = (4*(d:ℝ)+K*a^(κ/2))*R^(-κ)*(Real.log R)^(κ/2); ring

end StablePAM
