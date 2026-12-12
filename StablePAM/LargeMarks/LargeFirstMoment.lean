import StablePAM.LargeMarks.LargeFirstHeat
import StablePAM.LargeMarks.LargeFirstIntegrand
import StablePAM.LargeMarks.LargeFirstFreeze
import StablePAM.LargeMarks.LargeFirstProfile

/-! The critical moment of the first signed large-mark coefficient in Section 2. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b t T : ℝ}

private theorem integrate_first_profile {C : ℝ} {F : Ω → Atom (Fin d → ℝ) → ℝ}
    (hF : Measurable (Function.uncurry F)) (ha : 0<α) (hγ : 0<heatChaosGamma d α)
    (hβ : 0≤β) (hb : 1≤b) (ht : 0≤t) (x : Fin d → ℝ)
    (hm : ∀ z : Atom (Fin d → ℝ), (∫⁻ ω, ‖F ω z‖ₑ^α ∂P) ≤ ENNReal.ofReal C *
      (if 0<z.1 ∧ z.1<t then weightAll β z.2.2^α * heat (t-z.1) x z.2.1^α else 0)) :
    (∫⁻ ω, ∫⁻ z, ‖F ω z‖ₑ^α ∂(intensity d α).restrict (markSet (Ioc 1 b)) ∂P) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (α*β^α*Real.log b) *
        ENNReal.ofReal (heatChaosHp d α * t^(heatChaosGamma d α) / heatChaosGamma d α)) := by
  rw [lintegral_lintegral_swap (hF.eNorm.pow_const α).aemeasurable]
  apply (lintegral_mono hm).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_first_large_heat ha hγ hβ hb ht x]

/-- The order-one signed coefficient of the finite two-band expansion. -/
noncomputable def firstLargeCoefficient (N : Kernel Ω (Atom (Fin d → ℝ))) (α β a b : ℝ)
    (q : ℝ × (Fin d → ℝ)) (ω : Ω) : ℝ :=
  signedLargeTerm heat (weightAll β) (fun _ => 1) (mass α β a 1)
    ((N ω).restrict (markSet (Ioc a 1))) ((N ω).restrict (markSet (Ioc 1 b))) (mass α β 1 b) 1 q

private theorem first_integrand_mark_le (hα : 0<α) (cs : ℝ) (q : ℝ × (Fin d → ℝ))
    (z : Atom (Fin d → ℝ)) (hz : 0<z.1 ∧ z.1<q.1) (m : Measure (Atom (Fin d → ℝ))) :
    ‖largeFirstIntegrand β cs m q z‖ₑ^α ≤ weightAll β z.2.2^α *
      (solK heat (weightAll β) cs m (z.1,z.2.1) q *
        sol heat (weightAll β) 0 (fun _ => 1) cs m (z.1,z.2.1))^α := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hα.le]
  apply ENNReal.rpow_le_rpow _ hα.le
  simp only [largeFirstIntegrand,mediumWeight,ite_eq_left hz,ENNReal.toReal_mul,← mul_assoc]
  rw [Real.eNorm_eq_ofReal (by positivity)]
  simp only [← ENNReal.toReal_mul, ENNReal.ofReal_toReal_le]

/-- The critical power moment of the actual signed coefficient. The exact
flat heat integral retains the time factor even arbitrarily close to zero. -/
theorem firstLargeCoefficient_moment (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2<1)
    (hβ : 0≤β) (hβ1 : β≤1) (hac : 0<a) (ha1 : a≤1) (hb : 1≤b)
    (ht : 0≤t) (htT : t≤T) (x : Fin d → ℝ) :
    (∫⁻ ω, ‖firstLargeCoefficient N α β a b (t,x) ω‖ₑ^α ∂P) ≤
      ENNReal.ofReal (poissonMomentCost α) * (ENNReal.ofReal (largeFirstProfileConstant d α T) *
        (ENNReal.ofReal (α*β^α*Real.log b) *
          ENNReal.ofReal (heatChaosHp d α*t^(heatChaosGamma d α)/heatChaosGamma d α))) := by
  let A := markSet (X := Fin d → ℝ) (Ioc a 1)
  let B := markSet (X := Fin d → ℝ) (Ioc 1 b)
  let c := mass α β a 1
  let q := (t,x)
  let F := fun ω z => largeFirstIntegrand β c ((N ω).restrict A) q z
  let C := largeFirstProfileConstant d α T
  have hA : MeasurableSet A := measurableSet_markSet measurableSet_Ioc
  have hB : MeasurableSet B := measurableSet_markSet measurableSet_Ioc
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'.1
  have ha0 := zero_lt_one.trans ha
  have hγ : 0 < heatChaosGamma d α := sub_pos.mpr hd
  have hrec := ae_signedLargeTerm_one_Ioc hN ha hβ hac ha1 hb q ht
  have hF : Measurable (Function.uncurry F) := measurable_largeFirstIntegrand_kernel β c (N.restrict hA) q
  have h := lintegral_frozen_compInt_rpow_le hN hA hB hdis
    (fun z m => largeFirstIntegrand β c m q z) (measurable_largeFirstIntegrand_finitize α β a q)
    (hrec.mono fun _ hw => hw.2.1.hasFiniteIntegral.ne) ha ha2
  have he : (∫⁻ ω, ‖firstLargeCoefficient N α β a b q ω‖ₑ^α ∂P) =
      ∫⁻ ω, ‖(∫ z, F ω z ∂(N ω).restrict B) - ∫ z, F ω z ∂(intensity d α).restrict B‖ₑ^α ∂P :=
    lintegral_congr_ae (hrec.mono fun _ hw => congrArg (fun v : ℝ => ‖v‖ₑ^α) hw.2.2)
  apply he.le.trans (h.trans (mul_le_mul' le_rfl ?_))
  apply integrate_first_profile hF ha0 hγ hβ hb ht x
  intro z
  by_cases hz : 0<z.1 ∧ z.1<t
  · rw [ite_eq_left hz]
    have H := lintegral_largeFirstProfile_rpow_le hN ha ha2 hd hβ hβ1 hac ha1 hz.1.le hz.2.le htT z.2.1 x
    calc
      _ ≤ ∫⁻ ω, weightAll β z.2.2^α * largeFirstProfile α β a (z.1,z.2.1) q (N ω)^α ∂P :=
        lintegral_mono fun ω => first_integrand_mark_le ha0 c q z hz ((N ω).restrict A)
      _ = _ := lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha0.le ENNReal.ofReal_ne_top)
      _ ≤ _ := (mul_le_mul' le_rfl H).trans_eq (by ac_rfl)
  · simp [F,largeFirstIntegrand,mediumWeight,q,hz,ENNReal.zero_rpow_of_pos ha0]

/-- Explicit finite constant in the order-one norm bound, uniform over all
positive lower cutoffs and all finite upper cutoffs. -/
noncomputable def firstLargeNormConstant (d : ℕ) (α T : ℝ) : ℝ :=
  (poissonMomentCost α * largeFirstProfileConstant d α T *
    (heatChaosHp d α * T^(heatChaosGamma d α) / heatChaosGamma d α))^(1/α)

theorem firstLargeCoefficient_eLpNorm_le (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2<1)
    (hβ : 0≤β) (hβ1 : β≤1) (hac : 0<a) (ha1 : a≤1) (hb : 1≤b)
    (ht : 0≤t) (htT : t≤T) (x : Fin d → ℝ) :
    eLpNorm (firstLargeCoefficient N α β a b (t,x)) (ENNReal.ofReal α) P ≤
      ENNReal.ofReal (firstLargeNormConstant d α T * (α*β^α*Real.log b)^(1/α)) := by
  have ha0 := zero_lt_one.trans ha
  have hγ : 0 < heatChaosGamma d α := sub_pos.mpr hd
  have hcost : 0≤poissonMomentCost α := by unfold poissonMomentCost; positivity [sub_pos.mpr ha,sub_pos.mpr ha2]
  have hprof : 0 ≤ largeFirstProfileConstant d α T := by unfold largeFirstProfileConstant; positivity
  have hfac : 0 ≤ heatChaosHp d α * T ^ heatChaosGamma d α / heatChaosGamma d α :=
    div_nonneg (mul_nonneg (heatChaosHp_pos ha0).le (Real.rpow_nonneg (ht.trans htT) _)) hγ.le
  have hm : 0 ≤ α*β^α*Real.log b := by positivity [Real.log_nonneg hb]
  obtain ⟨v,u,hv,_⟩ := (cutoffSol_compensated_mark_expansion hN ha hβ hac ha1 hb (t,x) ht).2.2
  have hmeas : AEStronglyMeasurable (firstLargeCoefficient N α β a b (t,x)) P :=
    (Lp.aestronglyMeasurable (v 1)).congr (hv 1)
  have H := firstLargeCoefficient_moment hN ha ha2 hd hβ hβ1 hac ha1 hb ht htT x
  have htime : t^heatChaosGamma d α ≤ T^heatChaosGamma d α := Real.rpow_le_rpow ht htT hγ.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal ha0.le]
  rw [firstLargeNormConstant, ←Real.mul_rpow (mul_nonneg (mul_nonneg hcost hprof) hfac) hm,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcost hprof) hfac) hm) (one_div_pos.mpr ha0).le]
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr ha0).le
  apply H.trans
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hcost hprof) hfac),
    ENNReal.ofReal_mul (mul_nonneg hcost hprof),ENNReal.ofReal_mul hcost]
  calc
    _ ≤ ENNReal.ofReal (poissonMomentCost α) * (ENNReal.ofReal (largeFirstProfileConstant d α T) *
        (ENNReal.ofReal (α*β^α*Real.log b) * ENNReal.ofReal (heatChaosHp d α*T^(heatChaosGamma d α)/heatChaosGamma d α))) := by
      gcongr
      exact (heatChaosHp_pos ha0).le
    _ = _ := by ac_rfl

end StablePAM
