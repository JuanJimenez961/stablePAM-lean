import StablePAM.Moments.SmallKernelChaos

/-! Differences of individual compensated chaoses on nested finite mark bands. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
private abbrev Pnt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev Atm (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atm d)} [IsSFiniteKernel N] {α β a a' b p l T : ℝ}

private theorem difference_step (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha' : 0 < a') (haa : a' ≤ a) (hab : a ≤ b) (hp : 1 < p) (hp2 : p < 2)
    (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    let U := smallKernelChaosVersion α β a' b l y n
    let D := fun u m => U u m - smallKernelChaosVersion α β a b l y n u m
    let H := fun (f : Pnt d → Measure (Atm d) → ℝ) =>
      ∫⁻ s in Ioo l q.1, ∫⁻ x, heat (q.1-s) q.2 x ^ p * ∫⁻ ω, ‖f (s,x) (N ω)‖ₑ ^ p ∂P
    (∫⁻ ω, ‖smallKernelChaos α β a' b l y (n+1) q (N ω) -
      smallKernelChaos α β a b l y (n+1) q (N ω)‖ₑ^p ∂P) ≤ ENNReal.ofReal (poissonMomentCost p) *
      ((∫⁻ z, weight β a b z ^ p ∂levyMeasure α) * H D +
       (∫⁻ z, weight β a' a z ^ p ∂levyMeasure α) * H U) := by
  let U := smallKernelChaosVersion α β a' b l y n
  let V := smallKernelChaosVersion α β a b l y n
  let D := fun u m => U u m - V u m
  let J := fun k => fieldLink (weight β k b) l q (smallKernelChaosVersion α β k b l y n)
  let Δ := fun z m => J a' z m - J a z m
  have hU (k : ℝ) := measurable_smallKernelChaosVersion α β k b l y n
  have hJ (k : ℝ) : Measurable (uncurry (J k)) := measurable_fieldLink (measurable_weight _ _ _) l q (hU k)
  have hP (k : ℝ) : IsPredictableFun (J k) := isPredictableFun_fieldLink _ _ _
    (smallKernelChaosVersion_add_dirac α β k b l y n)
  have hΔ : Measurable (uncurry Δ) := (hJ a').sub (hJ a)
  have hpr : IsPredictableFun Δ := by
    intro z z' m hz
    simp only [Δ,hP a' z z' m hz,hP a z z' m hz]
  have hfin (k : ℝ) (hk : 0 < k) (hk1 : k ≤ b) := lintegral_smallKernelChaos_fieldLink_ne_top hN hα hβ hk hk1 l y n q
  have hJm (k : ℝ) : Measurable (fun ω => ∫⁻ z, ‖J k z (N ω)‖ₑ ∂intensity d α) :=
    ((measurable_comp_kernel (N := N) (hJ k)).comp measurable_swap).eNorm.lintegral_prod_right'
  have hsec (k : ℝ) (m : Measure (Atom (Fin d → ℝ))) : Measurable (fun z => J k z m) :=
    (hJ k).comp (measurable_id.prodMk measurable_const)
  have hint : (∫⁻ ω, ∫⁻ z, ‖Δ z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin a' ha' (haa.trans hab),hfin a (ha'.trans_le haa) hab⟩)
    rw [← lintegral_add_left (hJm a')]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← lintegral_add_left (hsec a' (N ω)).eNorm]
    exact lintegral_mono fun _ => eNorm_sub_le
  have heq : ∀ᵐ ω ∂P, smallKernelChaos α β a' b l y (n+1) q (N ω) -
      smallKernelChaos α β a b l y (n+1) q (N ω) = compInt Δ (intensity d α) (N ω) := by
    filter_upwards [ae_integrable_smallKernelChaos_fieldLink hN hα hβ ha' (haa.trans hab) l y n q,
      ae_integrable_smallKernelChaos_fieldLink hN hα hβ (ha'.trans_le haa) hab l y n q,
      ae_smallKernelChaos_succ hN β a' b l y n q,ae_smallKernelChaos_succ hN β a b l y n q]
      with ω h1 h2 e1 e2
    rw [e1,e2,show compInt Δ _ (N ω) = _ from compInt_sub h1.1 h2.1 h1.2 h2.2]
  have split (z : Atom (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) :
      ‖Δ z m‖ₑ ^ p = ‖fieldLink (weight β a b) l q D z m‖ₑ^p +
        ‖fieldLink (weight β a' a) l q U z m‖ₑ^p := by
    by_cases ht : l < z.1 ∧ z.1 < q.1
    · by_cases h1 : z.2.2 ∈ Ioc a b
      · have h2 : z.2.2 ∈ Ioc a' b := ⟨haa.trans_lt h1.1,h1.2⟩
        have h3 : z.2.2 ∉ Ioc a' a := fun h => (not_le.mpr h1.1) h.2
        simp [Δ,J,fieldLink,link_of_mem heat _ l ht,weight,h1,h2,h3,D,U,V,mul_sub,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
      · by_cases h2 : z.2.2 ∈ Ioc a' b
        · have h3 : z.2.2 ∈ Ioc a' a := ⟨h2.1,le_of_not_gt fun h => h1 ⟨h,h2.2⟩⟩
          simp [Δ,J,fieldLink,link_of_mem heat _ l ht,weight,h1,h2,h3,U,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
        · have h3 : z.2.2 ∉ Ioc a' a := fun h => h2 ⟨h.1,h.2.trans hab⟩
          simp [Δ,J,fieldLink,link_of_mem heat _ l ht,weight,h1,h2,h3,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
    · simp [Δ,J,fieldLink,link,ht,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
  have hmD : Measurable (uncurry D) := (hU a').sub (hU a)
  have hkey := measurable_fieldLink (measurable_weight β a b) l q hmD
  have hleft (ω : Ω) : Measurable (fun z => ‖fieldLink (weight β a b) l q D z (N ω)‖ₑ^p) :=
    (hkey.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const p
  have houter : Measurable (fun ω => ∫⁻ z, ‖fieldLink (weight β a b) l q D z (N ω)‖ₑ^p ∂intensity d α) :=
    (((measurable_comp_kernel (N := N) hkey).comp measurable_swap).eNorm.pow_const p).lintegral_prod_right'
  have hb := lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    MeasurableSet.univ hΔ (by simp) hpr hint hp hp2
  simp_rw [split,lintegral_add_left (hleft _)] at hb
  rw [lintegral_add_left houter] at hb
  calc
    _ = _ := lintegral_congr_ae (heq.mono fun ω h => congrArg (fun v : ℝ => ‖v‖ₑ^p) h)
    _ ≤ _ := hb.trans (mul_le_mul' le_rfl (add_le_add
      (lintegral_fieldLink_le (N := N) (P := P) (α := α) (measurable_weight β a b) l q hmD (zero_lt_one.trans hp))
      (lintegral_fieldLink_le (N := N) (P := P) (α := α) (measurable_weight β a' a) l q (hU a') (zero_lt_one.trans hp))))


private theorem mark_energy {c u : ℝ} (ha : 0 < α) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hp : α < p) :
    (∫⁻ z, weight β c u z ^ p ∂levyMeasure α) ≤
      ENNReal.ofReal (α/(p-α)*β^p) * ENNReal.ofReal (u^(p-α)) := by
  apply (lintegral_weight_rpow_le ha.le hβ hc hp).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity [sub_pos.mpr hp])]
  congr 1; ring

private theorem conv_bound (q : Pnt d) (F : Pnt d → ℝ≥0∞) (B : Pnt d → ℝ≥0∞)
    (L : ℝ≥0∞) (hL : L ≠ ⊤) (h : ∀ r ∈ Ioo l q.1, ∀ x, F (r,x) ≤ L*B (r,x)) :
    (∫⁻ r in Ioo l q.1, ∫⁻ x, heat (q.1-r) q.2 x ^ p * F (r,x)) ≤
      L * ∫⁻ r in Ioo l q.1, ∫⁻ x, heat (q.1-r) q.2 x ^ p * B (r,x) := by
  rw [← lintegral_const_mul' _ _ hL]
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  rw [← lintegral_const_mul' _ _ hL]
  apply lintegral_mono; intro x
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (h r hr x)

/-- Each changed mark costs a factor a^(p−α) in p-energy. Disjoint last-mark
bands make these n contributions additive before taking the p-th root. -/
theorem smallKernelChaos_difference_p_moment (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (ha' : 0 < a') (haa : a' ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2<1)
    (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : l < q.1) :
    (∫⁻ ω, ‖smallKernelChaos α β a' b l y n q (N ω) -
        smallKernelChaos α β a b l y n q (N ω)‖ₑ^p ∂P) ≤
      ((n:ℝ≥0∞)*ENNReal.ofReal (a^(p-α))) *
        (ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
        ENNReal.ofReal ((q.1-l)^((n:ℝ)*heatChaosGamma d p)) * heat (q.1-l) q.2 y ^ p) := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have ha0 := zero_lt_one.trans ha
  have haL := ha'.trans_le haa
  let A := ENNReal.ofReal (a^(p-α))
  let M := ENNReal.ofReal (α/(p-α)*β^p)
  have hZ : (∫⁻ z, weight β a b z ^p ∂levyMeasure α) ≤ M := by
    apply (mark_energy ha0 hβ haL.le hp).trans
    have h := Real.rpow_le_one (haL.le.trans hab) hb (sub_pos.mpr hp).le
    exact (mul_le_mul' (le_refl M) (ENNReal.ofReal_le_ofReal h)).trans_eq (by simp)
  have hS : (∫⁻ z, weight β a' a z ^p ∂levyMeasure α) ≤ M*A := mark_energy ha0 hβ ha'.le hp
  induction n generalizing q with
  | zero => simp [smallKernelChaos,ENNReal.zero_rpow_of_pos hp0]
  | succ n ih =>
    let B := fun u : Pnt d => ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
        ENNReal.ofReal ((u.1-l)^((n:ℝ)*heatChaosGamma d p)) * heat (u.1-l) u.2 y ^ p
    let U := smallKernelChaosVersion α β a' b l y n
    let V := smallKernelChaosVersion α β a b l y n
    let E := fun u : Pnt d => ∫⁻ ω, ‖U u (N ω) - V u (N ω)‖ₑ ^ p ∂P
    let F := fun u : Pnt d => ∫⁻ ω, ‖U u (N ω)‖ₑ ^ p ∂P
    let H := fun f : Pnt d → ℝ≥0∞ => ∫⁻ r in Ioo l q.1, ∫⁻ x, heat (q.1-r) q.2 x ^p * f (r,x)
    have hE : H E ≤ ((n:ℝ≥0∞)*A) * H B := by
      apply conv_bound q E B _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      intro r hr x
      apply le_trans _ (ih (r,x) hr.1)
      apply lintegral_mono_ae; filter_upwards [ae_finitize_eq hN] with ω hh
      simp only [U,V,smallKernelChaosVersion,hh,le_refl]
    have hF : H F ≤ H B := by
      apply (conv_bound q F B 1 (by simp) ?_).trans_eq (one_mul _)
      intro r hr x
      rw [one_mul]
      apply le_trans _ (smallKernelChaos_p_moment hN ha hβ ha' (haa.trans hab) hb hp hp2 hd y n (r,x) hr.1)
      apply lintegral_mono_ae; filter_upwards [ae_finitize_eq hN] with ω hh
      simp only [U,smallKernelChaosVersion,hh,le_refl]
    have hs := difference_step (l := l) hN ha hβ ha' haa hab (ha.trans hp) hp2 y n q
    apply hs.trans
    apply (mul_le_mul' (le_refl _) (add_le_add (mul_le_mul' hZ hE) (mul_le_mul' hS hF))).trans
    calc
      _ = (((n:ℝ≥0∞)+1)*A) * (ENNReal.ofReal (poissonMomentCost p)*M*H B) := by ring
      _ ≤ _ := by
        rw [show ENNReal.ofReal (poissonMomentCost p)*M*H B = _ from
          smallKernelChaos_envelope_convolution ha hβ hp hp2 hd y n q hq]
        simp only [A,Nat.cast_succ,le_refl]

/-- The two-cutoff estimate for an individual point-source chaos. The sharper
factor n^(1/p) follows from summing disjoint mark energies. -/
theorem smallKernelChaos_difference_eLpNorm_le (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (ha' : 0 < a') (haa : a' ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2<1)
    (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : l < q.1) (hT : q.1-l ≤ T) :
    eLpNorm (fun ω => smallKernelChaos α β a' b l y n q (N ω) -
      smallKernelChaos α β a b l y n q (N ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((n:ℝ)^(1/p)*a^((p-α)/p)) *
        (ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-l) q.2 y) := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hroot : 0 < 1/p := by positivity
  have hameas (k : ℝ) : Measurable (fun ω => smallKernelChaos α β k b l y n q (N ω)) :=
    (measurable_smallKernelChaos N α β k b l y n).comp (measurable_const.prodMk measurable_id)
  have hm : AEStronglyMeasurable (fun ω => smallKernelChaos α β a' b l y n q (N ω) - smallKernelChaos α β a b l y n q (N ω)) P := ((hameas a').sub (hameas a)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    hm, ENNReal.toReal_ofReal hp0.le]
  apply (ENNReal.rpow_le_rpow (smallKernelChaos_difference_p_moment hN ha hβ ha' haa hab hb hp hp2 hd y n q hq) hroot.le).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ hroot.le]
  apply mul_le_mul' _ (smallKernelChaos_envelope_root ha hβ hp hp2 hd y n q hq hT)
  have hz := (ha'.trans_le haa).le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hz _)) hroot.le,
    Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hz _), ← Real.rpow_mul hz, mul_one_div]
  
/-- The manuscript's linear-in-n form of the individual two-cutoff bound. -/
theorem smallKernelChaos_difference_eLpNorm_le_linear (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (ha' : 0 < a') (haa : a' ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2<1)
    (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : l < q.1) (hT : q.1-l ≤ T) :
    eLpNorm (fun ω => smallKernelChaos α β a' b l y n q (N ω) -
      smallKernelChaos α β a b l y n q (N ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((n:ℝ)*a^((p-α)/p)) *
        (ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-l) q.2 y) := by
  apply (smallKernelChaos_difference_eLpNorm_le hN ha hβ ha' haa hab hb hp hp2 hd y n q hq hT).trans
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) le_rfl
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (ha'.trans_le haa).le _)
  have hp0 := zero_lt_one.trans (ha.trans hp)
  rcases n with _ | n
  · simp [Real.zero_rpow (inv_ne_zero hp0.ne')]
  · apply Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.succ_pos n)
    exact (div_le_one (zero_lt_one.trans (ha.trans hp))).mpr (ha.trans hp).le

end StablePAM
