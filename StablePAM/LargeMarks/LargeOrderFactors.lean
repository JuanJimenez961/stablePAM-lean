import StablePAM.LargeMarks.LargeFirstProfile
import StablePAM.LargeMarks.SignedRecursion

/-! Factorization of the past signed coefficient and future small-mark kernel. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
private abbrev Pt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (At d)} [IsSFiniteKernel N] {α β a b s t T : ℝ}

/-- The finite-band signed coefficient on the original noise, at any chaos order. -/
noncomputable def cutoffLargeCoefficient (N : Kernel Ω (At d)) (α β a b : ℝ) (n : ℕ) (q : Pt d) (ω : Ω) :=
  signedLargeTerm heat (weightAll β) (fun _ => 1) (mass α β a 1)
    ((N ω).restrict (markSet (Ioc a 1))) ((N ω).restrict (markSet (Ioc 1 b))) (mass α β 1 b) n q

private theorem chain₂_time {X : Type*} [MeasurableSpace X] (ρ : ℝ → X → X → ℝ≥0∞)
    (w : ℝ → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞) (m n : Measure (Atom X)) (s : ℝ) (i j : ℕ)
    (q : ℝ × X) (hq : q.1 ≤ s) :
    let A : Set (Atom X) := Prod.fst ⁻¹' Ioo 0 s
    chain₂ ρ w 0 g (m.restrict A) (n.restrict A) i j q = chain₂ ρ w 0 g m n i j q := by
  let A : Set (Atom X) := Prod.fst ⁻¹' Ioo 0 s
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_fst
  have step (k : Measure (Atom X)) (f F : ℝ × X → ℝ≥0∞) (he : ∀ v : ℝ × X, v.1 ≤ s → f v = F v)
      (v : ℝ × X) (hv : v.1 ≤ s) :
      (∫⁻ z, link ρ w 0 v z * f (z.1,z.2.1) ∂k.restrict A) = ∫⁻ z, link ρ w 0 v z * F (z.1,z.2.1) ∂k := by
    rw [← lintegral_indicator hA]; apply lintegral_congr; intro z
    by_cases hz : 0 < z.1 ∧ z.1 < v.1
    · rw [indicator_of_mem (show z ∈ A from ⟨hz.1,hz.2.trans_le hv⟩),he _ (hz.2.le.trans hv)]
    · by_cases hh : z ∈ A <;> simp [hh,link,hz]
  refine nat_two_induction (motive := fun i j => ∀ v : ℝ × X, v.1 ≤ s →
    chain₂ ρ w 0 g (m.restrict A) (n.restrict A) i j v = chain₂ ρ w 0 g m n i j v) ?_ ?_ ?_ ?_ i j q hq
  · simp only [chain₂_zero_zero,implies_true]
  · intro i ih v hv; simp only [chain₂_succ_zero]; exact step m _ _ ih v hv
  · intro j ih v hv; simp only [chain₂_zero_succ]; exact step n _ _ ih v hv
  · intro i j hi hj v hv; simp only [chain₂_succ_succ]; exact congrArg₂ (·+·) (step m _ _ hi v hv) (step n _ _ hj v hv)

/-- Both configuration inputs can be restricted to strict time before the endpoint. -/
theorem signedLargeTerm_restrict_open_time {X : Type*} [MeasurableSpace X] (ρ : ℝ → X → X → ℝ≥0∞)
    (w : ℝ → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞) (c : ℝ) (m n : Measure (Atom X)) (cl : ℝ) (j : ℕ) (q : ℝ × X) :
    let A : Set (Atom X) := Prod.fst ⁻¹' Ioo 0 q.1
    signedLargeTerm ρ w g c (m.restrict A) (n.restrict A) cl j q = signedLargeTerm ρ w g c m n cl j q := by
  simp only [signedLargeTerm,largePositiveTerm,chain₂_time ρ w g m n q.1 _ _ q le_rfl]

theorem measurable_cutoffLargeCoefficient (N : Kernel Ω (At d)) [IsSFiniteKernel N] (α β a b : ℝ)
    (n : ℕ) (q : Pt d) : Measurable (cutoffLargeCoefficient N α β a b n q) := by
  unfold cutoffLargeCoefficient signedLargeTerm
  apply Finset.measurable_fun_sum; intro ij _
  have h := measurable_largePositiveTerm_two heat (weightAll β) 0 (fun _ => 1)
    measurable_heat (measurable_weightAll β) measurable_const (mass α β a 1)
    (N.restrict (measurableSet_markSet (measurableSet_Ioc (a := a) (b := 1))))
    (N.restrict (measurableSet_markSet (measurableSet_Ioc (a := 1) (b := b)))) ij.2 q
  exact ((measurable_const.mul h).ennreal_toReal).const_mul _

theorem cutoffKernel_small_eq_restricted (α β a : ℝ) (s : ℝ) (y : Fin d → ℝ) (q : Pt d) (m : Measure (At d)) :
    cutoffKernel α β a 1 m s y q = solK heat (weightAll β) (mass α β a 1)
      (m.restrict (markSet (Ioc a 1))) (s,y) q :=
  sol_indicator heat (weightAll β) s (kprof heat s y) measurableSet_Ioc _ m q

attribute [local irreducible] sol largePositiveTerm finitize
/-- The future heat kernel and the entire signed past coefficient are independent
on the original noise space, for every order. -/
theorem indepFun_cutoffKernel_cutoffLargeCoefficient (hN : SatisfiesMecke N P (intensity d α))
    (β a b : ℝ) (n : ℕ) (s t : ℝ) (y x : Fin d → ℝ) :
    IndepFun (fun ω => cutoffKernel α β a 1 (N ω) s y (t,x)) (cutoffLargeCoefficient N α β a b n (s,y)) P := by
  let A : Set (At d) := Prod.fst ⁻¹' Ioo s t
  let B : Set (At d) := Prod.fst ⁻¹' Ioo 0 s
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_fst
  have hB : MeasurableSet B := measurableSet_Ioo.preimage measurable_fst
  let F := fun m : Measure (At d) => cutoffKernel α β a 1 (finitize ((intensity d α).restrict A) m) s y (t,x)
  let G := cutoffLargeCoefficient (finitize ((intensity d α).restrict B)) α β a b n (s,y)
  have hmF : Measurable F := (measurable_cutoffKernel (N := finitize ((intensity d α).restrict A)) s y).comp
    (measurable_const.prodMk measurable_id)
  have hmG : Measurable G := measurable_cutoffLargeCoefficient _ _ _ _ _ _ _
  have hD : Disjoint A B := (Set.disjoint_left.mpr (fun z (hz : z ∈ Ioo s t) (hz' : z ∈ Ioo 0 s) =>
    hz.1.not_gt hz'.2)).preimage Prod.fst
  apply ((indepFun_restrict_config hN hA hB hD).comp hmF hmG).congr
  · filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hA)] with ω h
    simp only [Kernel.restrict_apply] at h
    change cutoffKernel α β a 1 (finitize _ ((N ω).restrict A)) s y (t,x) = _
    rw [h]; exact sol_restrict_open_time heat _ _ _ _ s (t,x)
  · filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hB)] with ω h
    simp only [Kernel.restrict_apply] at h
    dsimp only [Function.comp_apply,G,cutoffLargeCoefficient]
    rw [h]
    have e (Z : Set ℝ) (hZ : MeasurableSet Z) :
        ((N ω).restrict B).restrict (markSet Z) = ((N ω).restrict (markSet Z)).restrict B := by
      rw [Measure.restrict_restrict (measurableSet_markSet hZ),Measure.restrict_restrict hB,inter_comm]
    rw [e _ measurableSet_Ioc,e _ measurableSet_Ioc]
    exact signedLargeTerm_restrict_open_time .. 

theorem lintegral_kernel_mul_largeOrderCoefficient (hN : SatisfiesMecke N P (intensity d α))
    (β a b p : ℝ) (n : ℕ) (s t : ℝ) (y x : Fin d → ℝ) :
    (∫⁻ ω, cutoffKernel α β a 1 (N ω) s y (t,x)^p * ‖cutoffLargeCoefficient N α β a b n (s,y) ω‖ₑ^p ∂P) =
      (∫⁻ ω, cutoffKernel α β a 1 (N ω) s y (t,x)^p ∂P) *
      ∫⁻ ω, ‖cutoffLargeCoefficient N α β a b n (s,y) ω‖ₑ^p ∂P := by
  have h := indepFun_cutoffKernel_cutoffLargeCoefficient hN β a b n s t y x
  have hk : Measurable fun ω => cutoffKernel α β a 1 (N ω) s y (t,x) :=
    (measurable_cutoffKernel (N := N) s y).comp (measurable_const.prodMk measurable_id)
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hk.pow_const p)
    ((measurable_cutoffLargeCoefficient N α β a b n (s,y)).eNorm.pow_const p)
    (h.comp (φ := fun u : ℝ≥0∞ => u^p) (ψ := fun v : ℝ => ‖v‖ₑ^p)
      (measurable_id.pow_const p) (measurable_id.eNorm.pow_const p))

/-- Uniform power-moment factor common to the initial profile and all heat links. -/
noncomputable def largeOrderFactorConstant (d : ℕ) (α T : ℝ) : ℝ :=
  let p := upperExponent d α
  let K := α/(p-α)
  (max (2*Real.exp (momentRate d (p-1) (4*K)*T)) (2*Real.exp (momentRate d (p-1) K*T)))^(α/p)

theorem largeOrderFactorConstant_pos (d : ℕ) (α T : ℝ) : 0 < largeOrderFactorConstant d α T := by
  unfold largeOrderFactorConstant
  apply Real.rpow_pos_of_pos
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) (le_max_left _ _)

private theorem small_alpha_factors (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (hβ1 : β≤1)
    (hac : 0<a) (ha1 : a≤1) (hs : 0≤s) (hst : s≤t) (htT : t≤T) (y x : Fin d → ℝ) :
    (∫⁻ ω, cutoffKernel α β a 1 (N ω) s y (t,x)^α ∂P) ≤
        ENNReal.ofReal (largeOrderFactorConstant d α T) * heat (t-s) x y^α ∧
    (∫⁻ ω, cutoffSol α β a 1 (N ω) (s,y)^α ∂P) ≤ ENNReal.ofReal (largeOrderFactorConstant d α T) := by
  let p := upperExponent d α
  let K := α/(p-α)
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec ha2 hd
  have hp' : α<p := hp
  have hK : 0≤K := div_nonneg (zero_lt_one.trans ha).le (sub_pos.mpr hp').le
  have hp0 : 0<p := zero_lt_one.trans (ha.trans hp')
  have hθ : 0<p-1 := sub_pos.mpr (ha.trans hp')
  have hθ1 : p-1<1 := by dsimp [p]; linarith
  have hk0 := mass_nonneg ha hβ hac ha1
  have hmass := lintegral_weight ha hβ hac ha1
  have hw : (∫⁻ z, weight β a 1 z^(1+(p-1)) ∂levyMeasure α) ≤ ENNReal.ofReal K := by
    rw [show 1+(p-1)=p by ring]
    apply (lintegral_weight_rpow_le (zero_lt_one.trans ha).le hβ hac.le hp').trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.one_rpow,mul_one,show α*β^p/(p-α)=K*β^p by dsimp [K]; ring]
    exact mul_le_of_le_one_right hK (Real.rpow_le_one hβ hβ1 hp0.le)
  let F := fun ω => cutoffKernel α β a 1 (N ω) s y (t,x)
  let G := fun ω => cutoffSol α β a 1 (N ω) (s,y)
  have hF : Measurable F := (measurable_cutoffKernel (N := N) s y).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_cutoffSol (N := N)).comp (measurable_const.prodMk measurable_id)
  let CF := 2*Real.exp (momentRate d (p-1) (4*K)*T)
  let CG := 2*Real.exp (momentRate d (p-1) K*T)
  have hFmom : (∫⁻ ω, F ω^p ∂P) ≤ ENNReal.ofReal CF * heat (t-s) x y^p := by
    have H := lintegral_solK_heat_rpow_le (meckeAfter_of_satisfiesMecke hN s) (measurable_weight β a 1)
      hk0 hmass hθ hθ1 hpd hK hw y (t,x) hst
    simp only [measure_univ,one_mul,show 1+(p-1)=p by ring] at H
    apply H.trans
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) le_rfl
    have hrate := momentRate_pos (mul_nonneg (by norm_num : (0:ℝ)≤4) hK) hpd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp; linarith : (t,x).1-s≤T) hrate.le)) (by norm_num)
  have hGmom : (∫⁻ ω, G ω^p ∂P) ≤ ENNReal.ofReal CG := by
    have H := lintegral_sol_heat_rpow_le hN (measurable_weight β a 1) hk0 hmass hθ hθ1 hpd hK hw (s,y) hs
    simp only [show 1+(p-1)=p by ring] at H
    exact H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hst.trans htT) (momentRate_pos hK hpd).le)) (by norm_num)))
  have hr := div_nonneg (zero_lt_one.trans ha).le hp0.le
  have hmax : 0 ≤ max CF CG := le_trans (by dsimp [CF]; positivity) (le_max_left _ _)
  have hlyF := lintegral_rpow_le_rpow_lintegral_mul (μ := P) hF (zero_lt_one.trans ha) hp'
  have hlyG := lintegral_rpow_le_rpow_lintegral_mul (μ := P) hG (zero_lt_one.trans ha) hp'
  simp only [measure_univ,ENNReal.one_rpow,mul_one] at hlyF hlyG
  constructor
  · apply hlyF.trans ((ENNReal.rpow_le_rpow (hFmom.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left CF CG)) le_rfl)) hr).trans_eq _)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul, show p*(α/p)=α by field_simp, ENNReal.ofReal_rpow_of_nonneg hmax hr]
    rfl
  · apply hlyG.trans ((ENNReal.rpow_le_rpow (hGmom.trans (ENNReal.ofReal_le_ofReal (le_max_right CF CG))) hr).trans_eq _)
    rw [ENNReal.ofReal_rpow_of_nonneg hmax hr]
    rfl

theorem lintegral_cutoffKernel_small_alpha_le (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (hβ1 : β≤1)
    (hac : 0<a) (ha1 : a≤1) (hs : 0≤s) (hst : s≤t) (htT : t≤T) (y x : Fin d → ℝ) :
    (∫⁻ ω, cutoffKernel α β a 1 (N ω) s y (t,x)^α ∂P) ≤
      ENNReal.ofReal (largeOrderFactorConstant d α T) * heat (t-s) x y^α :=
  (small_alpha_factors hN ha ha2 hd hβ hβ1 hac ha1 hs hst htT y x).1

theorem lintegral_cutoffSol_small_alpha_le (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (hβ1 : β≤1)
    (hac : 0<a) (ha1 : a≤1) (ht : 0≤t) (htT : t≤T) (x : Fin d → ℝ) :
    (∫⁻ ω, cutoffSol α β a 1 (N ω) (t,x)^α ∂P) ≤ ENNReal.ofReal (largeOrderFactorConstant d α T) :=
  (small_alpha_factors hN ha ha2 hd hβ hβ1 hac ha1 ht le_rfl htT x x).2

end StablePAM
