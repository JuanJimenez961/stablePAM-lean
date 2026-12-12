import StablePAM.LargeMarks.LargeOrderPredictable
import StablePAM.LargeMarks.LargeOrderFreeze
import StablePAM.LargeMarks.LargeOrderFactors

/-! Conditional and annealed critical moment inequalities for all signed
large-mark coefficients. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM
private abbrev Pt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (At d)} [IsSFiniteKernel N] {α β a b cs cl : ℝ}

attribute [local irreducible] solK sol largePositiveTerm signedLargeTerm

set_option maxHeartbeats 1200000 in
private lemma signed_order_first_energy (β cs cl : ℝ) (m n : Measure (At d)) [SFinite m] [SFinite n]
    {ν : Measure ℝ} [SFinite ν] (hcl : (∫⁻ z, weightAll β z ∂ν) = ENNReal.ofReal cl)
    (k : ℕ) (q : Pt d) (hq : 0≤q.1) :
    (∫⁻ z, ‖largeOrderIntegrand β cs cl k q z m n‖ₑ ∂(volume : Measure ℝ).prod (volume.prod ν)) ≤
      ∑ ij ∈ Finset.antidiagonal k, (‖(-cl)^ij.1‖ₑ * ENNReal.ofReal cl * timeFactor (ij.1+1) q.1) *
        largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs m n ij.2 q := by
  let Z := solK heat (weightAll β) cs m
  let W := mediumWeight Z (weightAll β) q
  let U := largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs m n
  let μ := (volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod ν)
  let H := fun (ij : ℕ × ℕ) (z : At d) => ‖(-cl)^ij.1‖ₑ * (W z * (timeFactor ij.1 z.1 * U ij.2 (z.1,z.2.1)))
  have mw : Measurable W := (measurable_mediumWeight (weightAll β) (measurable_solK heat (weightAll β) measurable_heat
    (measurable_weightAll β) cs m) (measurable_weightAll β)).comp (measurable_const.prodMk measurable_id)
  have mu (j) : Measurable (U j) := (measurable_largeOrderPositive_kernel β cs (Kernel.const Unit m) (Kernel.const Unit n) j).comp
    (measurable_id.prodMk (measurable_const (a := ())))
  have mh (ij : ℕ × ℕ) : Measurable (H ij) := measurable_const.mul (mw.mul
    (((measurable_timeFactor _).comp measurable_fst).mul ((mu _).comp (by fun_prop : Measurable (fun z : At d => (z.1,z.2.1))))))
  have hwise (z : At d) : ‖largeOrderIntegrand β cs cl k q z m n‖ₑ ≤ ∑ ij ∈ Finset.antidiagonal k, H ij z := by
    change ‖(W z).toReal * _‖ₑ ≤ _
    rw [eNorm_mul]
    unfold largeOrderCoefficient signedLargeTerm
    apply (mul_le_mul' (show ‖(W z).toReal‖ₑ ≤ W z by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
      (eNorm_sum_le _ _)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ij _
    dsimp only [H]
    rw [eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,mul_left_comm (W z)]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le)
  apply (lintegral_mono hwise).trans
  rw [lintegral_finsetSum _ fun ij _ => mh ij]
  apply Finset.sum_le_sum
  intro ij _
  dsimp only [H]
  rw [lintegral_const_mul' _ _ (eNorm_ne_top)]
  have hw : weightedInsertion Z (weightAll β) μ (U ij.2) ij.1 q ≤
      ENNReal.ofReal cl*timeFactor (ij.1+1) q.1*U ij.2 q := by
    rcases ij with ⟨h,j⟩
    cases j with
    | zero =>
      exact (weightedInsertion_comp_zero heat (weightAll β) (fun _ => 1) cs m n isTransitionDensity_heat
        (measurable_weightAll β) (isHarmonic_one 0) (ν := ν) h q hq).trans_le (by rw [hcl])
    | succ j =>
      apply le_trans (le_add_right le_rfl)
      exact (weightedInsertion_comp_succ heat (weightAll β) (fun _ => 1) cs m n isTransitionDensity_heat
        (measurable_weightAll β) (isHarmonic_one 0) (ν := ν) h j q).trans_le (by rw [hcl])
  exact (mul_le_mul' le_rfl hw).trans_eq (by dsimp only [U]; ac_rfl)

private lemma first_energy_ne_top (β cs cl : ℝ) (M K : Kernel Ω (At d)) [IsSFiniteKernel M] [IsSFiniteKernel K]
    {ν : Measure ℝ} [SFinite ν] (hl : (∫⁻ z, weightAll β z ∂ν) = ENNReal.ofReal cl)
    (k : ℕ) (q : Pt d) (hq : 0≤q.1)
    (hpos : ∀ j, (∫⁻ ω, largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs (M ω) (K ω) j q ∂P) ≠ ⊤) :
    (∫⁻ ω, ∫⁻ z, ‖largeOrderIntegrand β cs cl k q z (M ω) (K ω)‖ₑ ∂(volume : Measure ℝ).prod (volume.prod ν) ∂P) ≠ ⊤ := by
  let C := fun ij : ℕ × ℕ => ‖(-cl)^ij.1‖ₑ * ENNReal.ofReal cl * timeFactor (ij.1+1) q.1
  let U := fun j ω => largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs (M ω) (K ω) j q
  have hf (ij : ℕ × ℕ) : C ij ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hm (j) : Measurable (U j) := measurable_largePositiveTerm_two heat (weightAll β) 0 (fun _ => 1)
    measurable_heat (measurable_weightAll β) measurable_const cs M K j q
  apply ne_top_of_le_ne_top _ (lintegral_mono (fun ω => signed_order_first_energy β cs cl (M ω) (K ω) hl k q hq))
  change (∫⁻ ω, ∑ ij ∈ Finset.antidiagonal k, C ij*U ij.2 ω ∂P) ≠ ⊤
  rw [lintegral_finsetSum (f := fun ij ω => C ij*U ij.2 ω) _ (fun ij _ => measurable_const.mul (hm ij.2))]
  apply ENNReal.sum_ne_top.mpr
  intro ij _
  rw [lintegral_const_mul' _ _ (hf ij)]
  exact ENNReal.mul_ne_top (hf ij) (hpos ij.2)

private theorem first_mark_mass (ha : 1<α) (hβ : 0≤β) (hb : 1≤b) :
    (∫⁻ z in Ioc 1 b, weightAll β z ∂levyMeasure α) = ENNReal.ofReal (mass α β 1 b) :=
  (lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight ha hβ zero_lt_one hb)

private theorem critical_mark_mass (ha : 0<α) (hβ : 0≤β) (hb : 1≤b) :
    (∫⁻ z in Ioc 1 b, weightAll β z^α ∂levyMeasure α) = ENNReal.ofReal (α*β^α*Real.log b) := by
  have h := critical_mark_band ha hβ zero_lt_one hb
  rw [div_one] at h
  rw [← h]
  have H (z : ℝ) : weight β 1 b z ^ α = (Ioc 1 b).indicator (fun u => weightAll β u ^ α) z := by
    by_cases hz : z ∈ Ioc 1 b <;> simp [weight,weightAll,hz,ENNReal.zero_rpow_of_pos ha]
  simp_rw [H]
  rw [lintegral_indicator measurableSet_Ioc]

private theorem order_energy_space_time (M K : Kernel Ω (At d)) [IsSFiniteKernel M] [IsSFiniteKernel K]
    (ha : 0<α) (hβ : 0≤β) (hb : 1≤b) (cs cl : ℝ) (k : ℕ) (q : Pt d) :
    (∫⁻ ω, ∫⁻ z, ‖largeOrderIntegrand β cs cl k q z (M ω) (K ω)‖ₑ^α ∂(intensity d α).restrict (markSet (Ioc 1 b)) ∂P) ≤
      ENNReal.ofReal (α*β^α*Real.log b) * ∫⁻ r in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω,
        solK heat (weightAll β) cs (M ω) (r,y) q^α * ‖largeOrderCoefficient β cs cl (M ω) (K ω) k (r,y)‖ₑ^α ∂P := by
  let G := fun (v : Pt d) (ω : Ω) => solK heat (weightAll β) cs (M ω) v q^α * ‖largeOrderCoefficient β cs cl (M ω) (K ω) k v‖ₑ^α
  have mk := (measurable_solK_kernel heat (weightAll β) measurable_heat (measurable_weightAll β) cs M).comp
    (show Measurable (fun v : Pt d × Ω => ((v.1,q),v.2)) by fun_prop)
  have mG : Measurable (uncurry G) := (mk.pow_const α).mul ((measurable_largeOrderCoefficient_kernel β cs cl M K k).eNorm.pow_const α)
  have mF := (measurable_largeOrderIntegrand_kernel β cs cl k q M K).comp
    (show Measurable (fun v : Ω × At d => (v.2,v.1)) by fun_prop)
  rw [lintegral_lintegral_swap (mF.eNorm.pow_const α).aemeasurable]
  apply le_trans _ (show (∫⁻ z : At d, (if 0<z.1 ∧ z.1<q.1 then weightAll β z.2.2^α *
      (∫⁻ ω, G (z.1,z.2.1) ω ∂P) else 0) ∂(intensity d α).restrict (markSet (Ioc 1 b))) = _ from ?_).le
  · apply lintegral_mono; intro z
    dsimp only
    by_cases hz : 0<z.1 ∧ z.1<q.1
    · rw [ite_eq_left hz,← lintegral_const_mul' (weightAll β z.2.2^α) _ (ENNReal.rpow_ne_top_of_nonneg ha.le (show weightAll β z.2.2≠⊤ from ENNReal.ofReal_ne_top))]
      apply lintegral_mono; intro ω
      dsimp only [Function.comp_apply,Prod.swap_prod_mk,largeOrderIntegrand,mediumWeight,ite_eq_left hz,G]
      simp only [ite_eq_left hz,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
      rw [← mul_assoc]
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.mul_rpow_of_nonneg _ _ ha.le]
      apply ENNReal.rpow_le_rpow _ ha.le
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    · simp [largeOrderIntegrand,mediumWeight,hz,ENNReal.zero_rpow_of_pos ha]
  · have mI : Measurable (fun r => ∫⁻ ω, G r ω ∂P) := mG.lintegral_prod_right'
    rw [intensity_restrict_markSet,lintegral_intensity (fun z => weightAll β z^α) 0 ((measurable_weightAll β).pow_const α) mI q.1,
      critical_mark_mass ha hβ hb]

/-- The all-orders one-step inequality on the original noise. The mark budget
is exact; the previous signed coefficient remains inside the integral with the
future small-mark Green kernel. -/
theorem largeOrderCoefficient_step (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hβ : 0≤β) (hac : 0<a) (ha1 : a≤1) (hb : 1≤b) (k : ℕ) (q : Pt d) (hq : 0≤q.1) :
    (∫⁻ ω, ‖cutoffLargeCoefficient N α β a b (k+1) q ω‖ₑ^α ∂P) ≤
      ENNReal.ofReal (poissonMomentCost α)*ENNReal.ofReal (α*β^α*Real.log b) *
      ∫⁻ r in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, cutoffKernel α β a 1 (N ω) r y q^α *
        ‖cutoffLargeCoefficient N α β a b k (r,y) ω‖ₑ^α ∂P := by
  let A : Set (At d) := markSet (Ioc a 1)
  let B : Set (At d) := markSet (Ioc 1 b)
  have hA : MeasurableSet A := measurableSet_markSet measurableSet_Ioc
  have hB : MeasurableSet B := measurableSet_markSet measurableSet_Ioc
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'.1
  let M := N.restrict hA
  let K := N.restrict hB
  let cs := mass α β a 1
  let cl := mass α β 1 b
  let F := largeOrderIntegrand β cs cl k q
  have hF : Measurable (fun v : At d × Measure (At d) × Measure (At d) => F v.1
      (finitize ((intensity d α).restrict A) v.2.1) (finitize ((intensity d α).restrict B) v.2.2)) :=
    measurable_largeOrderIntegrand_kernel β cs cl k q ((finitize ((intensity d α).restrict A)).comap Prod.fst measurable_fst)
      ((finitize ((intensity d α).restrict B)).comap Prod.snd measurable_snd)
  have hpos (j : ℕ) : (∫⁻ ω, largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs (M ω) (K ω) j q ∂P) ≠ ⊤ := by
    have h := lintegral_largePositiveTerm_bands hN (measurableSet_Ioc (a := a) (b := 1)) (measurableSet_Ioc (a := 1) (b := b))
      (Set.disjoint_left.mpr (fun _ h h' => not_lt.mpr h.2 h'.1)) (measurable_weightAll β) (isHarmonic_one (d := d) 0)
      (mass_nonneg ha hβ hac ha1) (mass_nonneg ha hβ zero_lt_one hb)
      ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight ha hβ hac ha1)) (first_mark_mass ha hβ hb) j q hq
    exact h.trans_ne (by rw [mul_one]; exact ENNReal.ofReal_ne_top)
  have hint := first_energy_ne_top β cs cl M K (first_mark_mass ha hβ hb) k q hq hpos
  have hfin : (∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A) ((N ω).restrict B)‖ₑ ∂(intensity d α).restrict B ∂P) ≠ ∞ := by
    simpa only [F,M,K,Kernel.restrict_apply,B,intensity_restrict_markSet] using hint
  have hrec := (cutoffSol_compensated_mark_expansion hN ha hβ hac ha1 hb q hq).2.1
  have he : (fun ω => cutoffLargeCoefficient N α β a b (k+1) q ω) =ᵐ[P]
      fun ω => compInt (fun z n => F z ((N ω).restrict A) n) ((intensity d α).restrict B) ((N ω).restrict B) :=
    hrec.mono fun _ H => (H k).2.2
  rw [lintegral_congr_ae (he.mono (fun _ H => congrArg (fun x : ℝ => ‖x‖ₑ^α) H))]
  apply (lintegral_frozen_predictable_compInt_rpow_le hN hA hB hdis F hF (predictable_largeOrderIntegrand β cs cl k q)
    hfin ha ha2).trans
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  have hz (ω : Ω) (r : ℝ) (y : Fin d → ℝ) : solK heat (weightAll β) cs (M ω) (r,y) q = cutoffKernel α β a 1 (N ω) r y q := by
    unfold solK cutoffKernel
    exact (sol_indicator heat (weightAll β) r (kprof heat r y) (measurableSet_Ioc (a := a) (b := 1)) cs (N ω) q).symm
  have H := order_energy_space_time (P := P) M K (zero_lt_one.trans ha) hβ hb cs cl k q
  simp_rw [hz] at H
  simpa only [F,M,K,Kernel.restrict_apply,cs,cl,A,B,cutoffLargeCoefficient,largeOrderCoefficient] using H

/-- The conditional Poisson integral estimate in any fixed s-finite medium
with finite local solution at the endpoint. This contains no assumption on
any positive or signed coefficient of positive order. -/
theorem largeOrderCoefficient_step_fixed (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hβ : 0≤β) (hb : 1≤b) (cs : ℝ) (m : Measure (At d)) [SFinite m] (k : ℕ) (q : Pt d) (hq : 0≤q.1)
    (hm : sol heat (weightAll β) 0 (fun _ => 1) cs m q ≠ ⊤) :
    (∫⁻ u, ‖largeOrderCoefficient β cs (mass α β 1 b) m ((N u).restrict (markSet (Ioc 1 b))) (k+1) q‖ₑ^α ∂P) ≤
      ENNReal.ofReal (poissonMomentCost α)*ENNReal.ofReal (α*β^α*Real.log b) *
        ∫⁻ r in Ioo 0 q.1, ∫⁻ y, solK heat (weightAll β) cs m (r,y) q^α *
          ∫⁻ u, ‖largeOrderCoefficient β cs (mass α β 1 b) m ((N u).restrict (markSet (Ioc 1 b))) k (r,y)‖ₑ^α ∂P := by
  let B : Set (At d) := markSet (Ioc 1 b)
  have hB : MeasurableSet B := measurableSet_markSet measurableSet_Ioc
  let K := N.restrict hB
  let S : Kernel Ω (At d) := Kernel.const Ω m
  let cl := mass α β 1 b
  let ν := (levyMeasure α).restrict (Ioc 1 b)
  let μ := (intensity d α).restrict B
  let G := fun z n => largeOrderIntegrand β cs cl k q z m n
  have hK := satisfiesMecke_restrict hN hB
  have hpr : SatisfiesMecke K P ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod ν)) := by
    simpa only [K,ν,B,intensity_restrict_markSet] using hK
  have hcl := mass_nonneg ha hβ zero_lt_one hb
  have hz := first_mark_mass ha hβ hb
  have hpos (j : ℕ) : (∫⁻ u, largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs (S u) (K u) j q ∂P) ≠ ⊤ := by
    have he := lintegral_largePositiveTerm heat (weightAll β) 0 (fun _ => 1) hpr isTransitionDensity_heat
      (measurable_weightAll β) (isHarmonic_one 0) cs hcl hz m j q hq
    exact he.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
  have hfin := first_energy_ne_top β cs cl S K hz k q hq hpos
  have hint : (∫⁻ u, ∫⁻ z, ‖G z (K u)‖ₑ ∂μ ∂P) ≠ ∞ := by
    simpa only [G,S,Kernel.const_apply,μ,B,intensity_restrict_markSet] using hfin
  have hG : Measurable (fun v : At d × Measure (At d) => G v.1 (finitize μ v.2)) :=
    measurable_largeOrderIntegrand_kernel β cs cl k q (Kernel.const _ m) (finitize μ)
  have he (j) : ∀ᵐ u ∂P, largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs m (K u) j q ≠ ∞ :=
    (ae_lt_top (measurable_largePositiveTerm heat (weightAll β) 0 (fun _ => 1) measurable_heat
      (measurable_weightAll β) measurable_const cs m j q) (hpos j)).mono fun _ h => h.ne
  have hRec : (fun u => largeOrderCoefficient β cs cl m (K u) (k+1) q) =ᵐ[P] fun u => compInt G μ (K u) := by
    filter_upwards [ae_all_iff.mpr he] with u hu
    have hv := signedLargeTerm_recursion heat (weightAll β) (fun _ => 1) cs m (K u) isTransitionDensity_heat
      (measurable_weightAll β) (isHarmonic_one 0) hcl hz q hq hu k
    simpa only [G,compInt,μ,B,intensity_restrict_markSet,largeOrderIntegrand,largeOrderCoefficient] using hv.2.2
  change (∫⁻ u, ‖largeOrderCoefficient β cs cl m (K u) (k+1) q‖ₑ^α ∂P) ≤ _
  rw [lintegral_congr_ae (hRec.mono (fun _ H => congrArg (fun x : ℝ => ‖x‖ₑ^α) H))]
  apply (lintegral_compInt_rpow_le_finitize hK G hG (predictable_largeOrderIntegrand β cs cl k q m) hint ha ha2).trans
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  have H := order_energy_space_time (P := P) S K (zero_lt_one.trans ha) hβ hb cs cl k q
  simp only [S,Kernel.const_apply] at H
  have hInt (r : ℝ) (y : Fin d → ℝ) : Measurable (fun u => ‖largeOrderCoefficient β cs cl m (K u) k (r,y)‖ₑ^α) :=
    (((measurable_largeOrderCoefficient_kernel β cs cl S K k).comp
      (measurable_const.prodMk measurable_id : Measurable (fun u : Ω => ((r,y),u)))).eNorm.pow_const α)
  apply H.trans_eq
  congr 1
  apply lintegral_congr; intro r
  apply lintegral_congr; intro y
  exact lintegral_const_mul _ (hInt r y)

/-- For almost every actual small configuration, the conditional bound holds
on an independent copy of the large band. -/
theorem ae_largeOrderCoefficient_step_frozen (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hβ : 0≤β) (hac : 0<a) (ha1 : a≤1) (hb : 1≤b) (k : ℕ) (q : Pt d) (hq : 0≤q.1) :
    ∀ᵐ v ∂P, let m := (N v).restrict (markSet (Ioc a 1))
      let c := mass α β a 1
      (∫⁻ u, ‖largeOrderCoefficient β c (mass α β 1 b) m ((N u).restrict (markSet (Ioc 1 b))) (k+1) q‖ₑ^α ∂P) ≤
        ENNReal.ofReal (poissonMomentCost α)*ENNReal.ofReal (α*β^α*Real.log b) *
          ∫⁻ r in Ioo 0 q.1, ∫⁻ y, solK heat (weightAll β) c m (r,y) q^α *
            ∫⁻ u, ‖largeOrderCoefficient β c (mass α β 1 b) m ((N u).restrict (markSet (Ioc 1 b))) k (r,y)‖ₑ^α ∂P := by
  filter_upwards [ae_cutoffSol_lt_top hN ha hβ hac ha1 hq q.2] with v hv
  apply largeOrderCoefficient_step_fixed hN ha ha2 hβ hb _ _ k q hq
  exact (sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioc _ (N v) q).symm.trans_ne hv.ne

end StablePAM
