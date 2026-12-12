import StablePAM.Moments.SmallMarkBounds

/-! Difference equation for nested small-mark bands. The two contributions
have disjoint mark support before taking the p-th power. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a a' p l : ℝ}
  {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}

/-- Real, jointly measurable version of the small-mark solution with a general
initial profile. -/
noncomputable def smallProfile (α β a l : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) :=
  profileVersion α (weight β a 1) l g (mass α β a 1)

attribute [local irreducible] sol profileVersion

theorem smallProfile_difference_step (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha' : 0 < a') (haa : a' ≤ a) (ha : a ≤ 1) (hp : 1 < p) (hp2 : p < 2)
    (hg : IsHarmonic heat volume l g) (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) (hf : g q ≠ ∞) :
    let U := smallProfile α β a' l g
    let D := fun u m => U u m - smallProfile α β a l g u m
    let H := fun (f : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ) =>
      ∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p * ∫⁻ ω, ‖f (s,y) (N ω)‖ₑ ^ p ∂P
    (∫⁻ ω, ‖D q (N ω)‖ₑ^p ∂P) ≤ ENNReal.ofReal (poissonMomentCost p) *
      ((∫⁻ z, weight β a 1 z ^ p ∂levyMeasure α) * H D +
       (∫⁻ z, weight β a' a z ^ p ∂levyMeasure α) * H U) := by
  let U := smallProfile α β a' l g
  let V := smallProfile α β a l g
  let D := fun u m => U u m - V u m
  let J := fun k => fieldLink (weight β k 1) l q (smallProfile α β k l g)
  let Δ := fun z m => J a' z m - J a z m
  have hU (k : ℝ) : Measurable (uncurry (smallProfile α β k l g)) :=
    measurable_profileVersion α (measurable_weight β k 1) l _ hg.measurable
  have hJ (k : ℝ) : Measurable (uncurry (J k)) := measurable_fieldLink (measurable_weight _ _ _) l q (hU k)
  have hP (k : ℝ) : IsPredictableFun (J k) := isPredictableFun_fieldLink _ _ _
    (profileVersion_add_dirac _ _ _ _ _)
  have hΔ : Measurable (uncurry Δ) := (hJ a').sub (hJ a)
  have hpr : IsPredictableFun Δ := by
    intro z z' m hz
    simp only [Δ,hP a' z z' m hz,hP a z z' m hz]
  have hfin (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) : ∫⁻ ω, ∫⁻ z, ‖J k z (N ω)‖ₑ ∂intensity d α ∂P ≠ ∞ :=
    lintegral_fieldLink_profile_ne_top hN (measurable_weight _ _ _) hg (mass_nonneg hα hβ hk hk1)
      (lintegral_weight hα hβ hk hk1) q hf
  have hJm (k : ℝ) : Measurable (fun ω => ∫⁻ z, ‖J k z (N ω)‖ₑ ∂intensity d α) :=
    ((measurable_comp_kernel (N := N) (hJ k)).comp measurable_swap).eNorm.lintegral_prod_right'
  have hsec (k : ℝ) (m : Measure (Atom (Fin d → ℝ))) : Measurable (fun z => J k z m) :=
    (hJ k).comp (measurable_id.prodMk measurable_const)
  have hint : (∫⁻ ω, ∫⁻ z, ‖Δ z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin a' ha' (haa.trans ha),hfin a (ha'.trans_le haa) ha⟩)
    rw [← lintegral_add_left (hJm a')]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← lintegral_add_left (hsec a' (N ω)).eNorm]
    exact lintegral_mono fun _ => eNorm_sub_le
  have haei (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ)
    (hJ k) (by simp) (hP k) (hfin k hk hk1)
  have he (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) := ae_compInt_profile hN (measurable_weight β k 1) hg
    (mass_nonneg hα hβ hk hk1) (lintegral_weight hα hβ hk hk1) q hq hf
  have heq : ∀ᵐ ω ∂P, D q (N ω) = compInt Δ (intensity d α) (N ω) := by
    filter_upwards [haei a' ha' (haa.trans ha),haei a (ha'.trans_le haa) ha,he a' ha' (haa.trans ha),
      he a (ha'.trans_le haa) ha,ae_finitize_eq hN] with ω h1 h2 e1 e2 hNF
    change _ = compInt (fun z m => J a' z m - J a z m) _ _
    rw [compInt_sub h1.1 h2.1 h1.2 h2.2]
    change compInt (J a') _ _ = _ at e1
    change compInt (J a) _ _ = _ at e2
    rw [e1,e2]
    simp only [D,U,V,smallProfile,profileVersion,hNF]
    ring
  have split (z : Atom (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) :
      ‖Δ z m‖ₑ ^ p = ‖fieldLink (weight β a 1) l q D z m‖ₑ^p +
        ‖fieldLink (weight β a' a) l q U z m‖ₑ^p := by
    by_cases ht : l < z.1 ∧ z.1 < q.1
    · by_cases h1 : z.2.2 ∈ Ioc a 1
      · have h2 : z.2.2 ∈ Ioc a' 1 := ⟨haa.trans_lt h1.1,h1.2⟩
        have h3 : z.2.2 ∉ Ioc a' a := fun h => (not_le.mpr h1.1) h.2
        simp [Δ,J,fieldLink,link_of_mem heat _ l ht,weight,h1,h2,h3,D,U,V,mul_sub,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
      · by_cases h2 : z.2.2 ∈ Ioc a' 1
        · have h3 : z.2.2 ∈ Ioc a' a := ⟨h2.1,le_of_not_gt fun h => h1 ⟨h,h2.2⟩⟩
          simp [Δ,J,fieldLink,link_of_mem heat _ l ht,weight,h1,h2,h3,U,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
        · have h3 : z.2.2 ∉ Ioc a' a := fun h => h2 ⟨h.1,h.2.trans ha⟩
          simp [Δ,J,fieldLink,link_of_mem heat _ l ht,weight,h1,h2,h3,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
    · simp [Δ,J,fieldLink,link,ht,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
  have hmD : Measurable (uncurry D) := (hU a').sub (hU a)
  have hkey := measurable_fieldLink (measurable_weight β a 1) l q hmD
  have hleft (ω : Ω) : Measurable (fun z => ‖fieldLink (weight β a 1) l q D z (N ω)‖ₑ^p) :=
    (hkey.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const p
  have houter : Measurable (fun ω => ∫⁻ z, ‖fieldLink (weight β a 1) l q D z (N ω)‖ₑ^p ∂intensity d α) :=
    (((measurable_comp_kernel (N := N) hkey).comp measurable_swap).eNorm.pow_const p).lintegral_prod_right'
  have hb := lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    MeasurableSet.univ hΔ (by simp) hpr hint hp hp2
  simp_rw [split,lintegral_add_left (hleft _)] at hb
  rw [lintegral_add_left houter] at hb
  calc
    _ = _ := lintegral_congr_ae (heq.mono fun ω h => congrArg (fun v : ℝ => ‖v‖ₑ^p) h)
    _ ≤ _ := hb.trans (mul_le_mul' le_rfl (add_le_add
      (lintegral_fieldLink_le (N := N) (P := P) (α := α) (measurable_weight β a 1) l q hmD (zero_lt_one.trans hp))
      (lintegral_fieldLink_le (N := N) (P := P) (α := α) (measurable_weight β a' a) l q (hU a') (zero_lt_one.trans hp))))

end StablePAM
