import StablePAM.LargeMarks.LargeOrderHeat
import StablePAM.LargeMarks.LargeOrderFactors
import StablePAM.LargeMarks.CompensatedMarkExpansion
import StablePAM.LargeMarks.LargeOrderStep

/-! Critical alpha-moments of every signed coefficient V_n in the finite-band
expansion, with constants uniform in the mark cutoffs. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b t T : ℝ}

private lemma cost_nonneg (ha : 1<α) (ha2 : α<2) : 0 ≤ poissonMomentCost α := by
  unfold poissonMomentCost
  positivity [sub_pos.mpr ha2,sub_pos.mpr ha]

noncomputable def largeOrderNormBase (d : ℕ) (α T : ℝ) : ℝ :=
  (largeOrderFactorConstant d α T)^(1/α)

noncomputable def largeOrderNormRate (d : ℕ) (α T : ℝ) : ℝ :=
  ((poissonMomentCost α * largeOrderFactorConstant d α T) * heatChaosHp d α *
    Real.Gamma (heatChaosGamma d α) * T^(heatChaosGamma d α))^(1/α)

lemma largeOrderNormBase_nonneg (_ha : 1<α) : 0 ≤ largeOrderNormBase d α T :=
  Real.rpow_nonneg (largeOrderFactorConstant_pos ..).le _

lemma largeOrderNormRate_nonneg (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hT : 0≤T) :
    0 ≤ largeOrderNormRate d α T := by
  unfold largeOrderNormRate
  have hg : 0<heatChaosGamma d α := sub_pos.mpr hd
  positivity [cost_nonneg ha ha2, largeOrderFactorConstant_pos d α T, heatChaosHp_pos (d := d) (zero_lt_one.trans ha),
    Real.Gamma_pos_of_pos hg]

/-- Power moment of the actual V_n. The ordered-time factor uses the observation
time t, while the small-mark moment constants are uniform to horizon T. -/
theorem cutoffLargeCoefficient_moment (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (hβ1 : β≤1)
    (hac : 0<a) (ha1 : a≤1) (hb : 1≤b) (ht : 0≤t) (htT : t≤T) (x : Fin d → ℝ) (n : ℕ) :
    let A := largeOrderFactorConstant d α T
    let m := α*β^α*Real.log b
    let D := poissonMomentCost α*A
    (∫⁻ ω, ‖cutoffLargeCoefficient N α β a b n (t,x) ω‖ₑ^α ∂P) ≤
      ENNReal.ofReal (A*((D*m)*heatChaosHp d α*Real.Gamma (heatChaosGamma d α))^n *
        largeOrderTime (heatChaosGamma d α) n t) := by
  let A := largeOrderFactorConstant d α T
  let m := α*β^α*Real.log b
  let B := poissonMomentCost α
  have hA : 0≤A := (largeOrderFactorConstant_pos ..).le
  have hB : 0≤B := cost_nonneg ha ha2
  have ha0 := zero_lt_one.trans ha
  have hm : 0≤m := by dsimp [m]; positivity [Real.log_nonneg hb]
  let E k s y := ∫⁻ ω, ‖cutoffLargeCoefficient N α β a b k (s,y) ω‖ₑ^α ∂P
  apply largeOrderHeat_induction ha0 (sub_pos.mpr hd) hA (mul_nonneg (mul_nonneg hB hA) hm) E _ _ n t ht htT x
  · intro s hs hT y
    have he := (cutoffSol_compensated_mark_expansion hN ha hβ hac ha1 hb (s,y) hs).1
    apply (lintegral_mono (g := fun ω => cutoffSol α β a 1 (N ω) (s,y)^α) (fun ω => ?_)).trans
      (lintegral_cutoffSol_small_alpha_le hN ha ha2 hd hβ hβ1 hac ha1 hs hT y)
    have hω : cutoffLargeCoefficient N α β a b 0 (s,y) ω = (cutoffSol α β a 1 (N ω) (s,y)).toReal :=
      (he ω).trans (congrArg ENNReal.toReal (sol_indicator heat (weightAll β) 0 (fun _ => 1)
        (measurableSet_Ioc (a := a) (b := 1)) (mass α β a 1) (N ω) (s,y)).symm)
    rw [hω,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le ha0.le
  · intro k u hu huT z
    have H := largeOrderCoefficient_step hN ha ha2 hβ hac ha1 hb k (u,z) hu
    apply H.trans
    have hin : (∫⁻ s in Ioo 0 u, ∫⁻ y, ∫⁻ ω, cutoffKernel α β a 1 (N ω) s y (u,z)^α *
        ‖cutoffLargeCoefficient N α β a b k (s,y) ω‖ₑ^α ∂P) ≤
        ENNReal.ofReal A * ∫⁻ s in Ioo 0 u, ∫⁻ y, heat (u-s) z y^α * E k s y := by
      simp_rw [← lintegral_const_mul' (ENNReal.ofReal A) _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioo fun s hs => lintegral_mono fun y => ?_
      rw [lintegral_kernel_mul_largeOrderCoefficient hN, ← mul_assoc]
      exact mul_le_mul' (lintegral_cutoffKernel_small_alpha_le hN ha ha2 hd hβ hβ1 hac ha1 hs.1.le hs.2.le huT y z) le_rfl
    apply (mul_le_mul' le_rfl hin).trans_eq
    rw [ENNReal.ofReal_mul (mul_nonneg hB hA),ENNReal.ofReal_mul hB]
    dsimp only [B,m]
    ac_rfl

/-- The manuscript's Gamma estimate for all orders. No cap on the finite mark
mass is needed for an individual coefficient. -/
theorem cutoffLargeCoefficient_eLpNorm_le (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (hβ1 : β≤1)
    (hac : 0<a) (ha1 : a≤1) (hb : 1≤b) (ht : 0≤t) (htT : t≤T) (x : Fin d → ℝ) (n : ℕ) :
    eLpNorm (cutoffLargeCoefficient N α β a b n (t,x)) (ENNReal.ofReal α) P ≤
      ENNReal.ofReal (largeOrderNormBase d α T * (largeOrderNormRate d α T * (α*β^α*Real.log b)^(1/α))^n /
        (Real.Gamma (1+(n:ℝ)*heatChaosGamma d α))^(1/α)) := by
  have ha0 := zero_lt_one.trans ha
  have hA := (largeOrderFactorConstant_pos d α T).le
  have hD := mul_nonneg (cost_nonneg ha ha2) hA
  have hm : 0≤α*β^α*Real.log b := by positivity [Real.log_nonneg hb]
  have hg : 0<heatChaosGamma d α := sub_pos.mpr hd
  have hH := (heatChaosHp_pos (d := d) ha0).le
  have h := cutoffLargeCoefficient_moment hN ha ha2 hd hβ hβ1 hac ha1 hb ht htT x n
  have hroot := largeOrderTime_root_bound hg ha0 hA hD hH hm ht htT n
  have hmeas : AEStronglyMeasurable (cutoffLargeCoefficient N α β a b n (t,x)) P := (measurable_cutoffLargeCoefficient N α β a b n (t,x)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal ha0.le]
  apply (ENNReal.rpow_le_rpow h (one_div_pos.mpr ha0).le).trans
  apply le_trans _ (ENNReal.ofReal_le_ofReal hroot)
  rw [ENNReal.ofReal_rpow_of_nonneg _ (one_div_pos.mpr ha0).le]
  positivity [largeOrderTime_nonneg hg ht n, Real.Gamma_pos_of_pos hg]

end StablePAM
