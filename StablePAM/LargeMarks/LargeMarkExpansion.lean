import StablePAM.LargeMarks.PositiveMarkSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! L¹ identification of the signed exponential coefficients for the original
noise split into small and large marks. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}
  {w : ℝ → ℝ≥0∞} {I J : Set ℝ} {cs cl : ℝ}

/-- Summing the explicit signed coefficients of the large-mark expansion
in L¹ gives the full two-band solution. Applies also to an unbounded upper
band with finite first mark mass. -/
theorem large_mark_expansion_L1 (hN : SatisfiesMecke N P (intensity d α))
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hIJ : Disjoint I J)
    (hw : Measurable w) (hcs : 0 ≤ cs) (hcl : 0 ≤ cl)
    (hs : ∫⁻ z in I, w z ∂levyMeasure α = ENNReal.ofReal cs)
    (hl : ∫⁻ z in J, w z ∂levyMeasure α = ENNReal.ofReal cl)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∃ (U : ℕ → Lp ℝ 1 P) (L : Lp ℝ 1 P),
      (∀ j, ∀ᵐ ω ∂P, U j ω = (largePositiveTerm heat w 0 (fun _ => 1) cs
        ((N ω).restrict (markSet I)) ((N ω).restrict (markSet J)) j q).toReal) ∧
      (∀ j, ‖U j‖ = (cl*q.1)^j / j.factorial) ∧
      Summable (fun j => ‖compensatedCoefficient (cl*q.1) U j‖) ∧
      HasSum (compensatedCoefficient (cl*q.1) U) L ∧
      ∀ᵐ ω ∂P, L ω = (sol heat w 0 (fun _ => 1) (cs+cl)
        ((N ω).restrict (markSet I) + (N ω).restrict (markSet J)) q).toReal := by
  let b := cl*q.1
  have hb : 0 ≤ b := mul_nonneg hcl hq
  let G := fun j (ω : Ω) => largePositiveTerm heat w 0 (fun _ => 1) cs
    ((N ω).restrict (markSet I)) ((N ω).restrict (markSet J)) j q
  have hG (j : ℕ) : Measurable (G j) := by
    simpa only [G,Kernel.restrict_apply] using measurable_largePositiveTerm_two heat w 0 (fun _ => 1)
      measurable_heat hw measurable_const cs (N.restrict (measurableSet_markSet hI))
      (N.restrict (measurableSet_markSet hJ)) j q
  have hmean (j : ℕ) : ∫⁻ ω, G j ω ∂P = ENNReal.ofReal (b^j/j.factorial) := by
    simpa only [G,b,sub_zero,mul_one] using lintegral_largePositiveTerm_bands hN hI hJ hIJ hw
      (isHarmonic_one 0) hcs hcl hs hl j q hq
  have hsme (j : ℕ) : AEStronglyMeasurable (fun ω => (G j ω).toReal) P := (hG j).ennreal_toReal.aestronglyMeasurable
  have hnorm (j : ℕ) : eLpNorm (fun ω => (G j ω).toReal) 1 P = ENNReal.ofReal (b^j/j.factorial) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hsme j),← hmean j]
    apply lintegral_congr_ae
    filter_upwards [ae_lt_top (hG j) ((hmean j).trans_ne ENNReal.ofReal_ne_top)] with ω h
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h.ne]
  have hm (j : ℕ) : MemLp (fun ω => (G j ω).toReal) 1 P := (hnorm j).trans_lt ENNReal.ofReal_lt_top
  let U := fun j => (hm j).toLp (fun ω => (G j ω).toReal)
  have hu (j : ℕ) : (fun ω => U j ω) =ᵐ[P] fun ω => (G j ω).toReal := (hm j).coeFn_toLp
  have huNorm (j : ℕ) : ‖U j‖ = b^j / j.factorial := by
    dsimp only [U]
    rw [Lp.norm_toLp,hnorm,ENNReal.toReal_ofReal (by positivity)]
  have hseries := hasSum_compensatedCoefficient hb U (fun j => (huNorm j).le)
  have hsum : ∑' j : ℕ, ENNReal.ofReal (b^j/j.factorial) = ENNReal.ofReal (Real.exp b) := by
    have h := tsum_pow_mul_ofReal_div_factorial (c := 1) zero_le_one (d := b) hb
    simpa only [ENNReal.ofReal_one,one_pow,one_mul] using h
  have hsumG : ∀ᵐ ω ∂P, (∑' j, G j ω) < ∞ := by
    apply ae_lt_top (Measurable.tsum hG)
    rw [lintegral_tsum (fun j => (hG j).aemeasurable)]
    simpa only [hmean,hsum] using (ENNReal.ofReal_ne_top (r := Real.exp b))
  have hlp : (∑' j, ‖U j‖ₑ) ≠ ∞ := by
    have e (j : ℕ) : ‖U j‖ₑ = ENNReal.ofReal (b^j/j.factorial) := by
      dsimp only [U]
      rw [Lp.eNorm_toLp,hnorm]
    simpa only [e,hsum] using (ENNReal.ofReal_ne_top (r := Real.exp b))
  let L := Real.exp (-b) • ∑' j, U j
  refine ⟨U,L,hu,huNorm,hseries.1,hseries.2,?_⟩
  filter_upwards [ae_all_iff.mpr hu,hsumG,Lp.hasSum_coeFn_tsum hlp,
    Lp.coeFn_smul (Real.exp (-b)) (∑' j, U j)] with ω he hfin hpoint hL
  have hreal : (∑' j, U j) ω = (∑' j, G j ω).toReal := by
    have h' : HasSum (fun j => (G j ω).toReal) ((∑' j, U j) ω) := hpoint.congr_fun (fun n => (he n).symm)
    apply h'.tsum_eq.symm.trans
    exact (ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hfin.ne (le_tsum (fun j => G j ω) n))).symm
  rw [sol_eq_tsum_largePositiveTerm heat w 0 (fun _ => 1) measurable_heat hw measurable_const,sub_zero]
  change (Real.exp (-b) • ∑' j, U j) ω = (ENNReal.ofReal (Real.exp (-b)) * ∑' j, G j ω).toReal
  rw [hL,Pi.smul_apply,smul_eq_mul,hreal,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]



/-- The actual signed series with its positive coefficients and L¹ sum. -/
def HasLargeMarkExpansion (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (β a cs cl : ℝ) (J : Set ℝ) (q : ℝ × (Fin d → ℝ)) (f : Ω → ℝ) : Prop :=
  ∃ (U : ℕ → Lp ℝ 1 P) (L : Lp ℝ 1 P),
    (∀ j, ∀ᵐ ω ∂P, U j ω = (largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs
      ((N ω).restrict (markSet (Ioc a 1))) ((N ω).restrict (markSet J)) j q).toReal) ∧
    (∀ j, ‖U j‖ = (cl*q.1)^j / j.factorial) ∧
    Summable (fun j => ‖compensatedCoefficient (cl*q.1) U j‖) ∧
    HasSum (compensatedCoefficient (cl*q.1) U) L ∧ ∀ᵐ ω ∂P, L ω = f ω

theorem cutoffSol_large_mark_expansion (hN : SatisfiesMecke N P (intensity d α))
    {β a b : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    HasLargeMarkExpansion N P β a (mass α β a 1) (mass α β 1 b) (Ioc 1 b) q
      (fun ω => (cutoffSol α β a b (N ω) q).toReal) := by
  have h := large_mark_expansion_L1 hN (I := Ioc a 1) (J := Ioc 1 b)
    measurableSet_Ioc measurableSet_Ioc (Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'.1)
    (measurable_weightAll β) (mass_nonneg hα hβ ha ha1) (mass_nonneg hα hβ zero_lt_one hb)
    ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ ha ha1))
    ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ zero_lt_one hb)) q hq
  obtain ⟨U,L,hu,hn,hs,he,hl⟩ := h
  refine ⟨U,L,hu,hn,hs,he,?_⟩
  filter_upwards [hl] with ω e
  rw [e]
  congr 1
  have hd : Disjoint (markSet (X := Fin d → ℝ) (Ioc a 1)) (markSet (Ioc 1 b)) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'.1
  rw [← Measure.restrict_union hd (measurableSet_markSet measurableSet_Ioc)]
  have hun : markSet (X := Fin d → ℝ) (Ioc a 1) ∪ markSet (Ioc 1 b) = markSet (Ioc a b) := by
    ext x
    change (x.2.2 ∈ Ioc a 1 ∨ x.2.2 ∈ Ioc 1 b) ↔ x.2.2 ∈ Ioc a b
    simp only [mem_Ioc]
    grind
  rw [hun,← sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioc,
    show mass α β a 1 + mass α β 1 b = mass α β a b by unfold mass; ring]
  rfl

theorem cutoffSolTop_large_mark_expansion (hN : SatisfiesMecke N P (intensity d α))
    {β a : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    HasLargeMarkExpansion N P β a (mass α β a 1) (massTop α β 1) (Ioi 1) q
      (fun ω => (cutoffSolTop α β a (N ω) q).toReal) := by
  have h := large_mark_expansion_L1 hN (I := Ioc a 1) (J := Ioi 1)
    measurableSet_Ioc measurableSet_Ioi (Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h')
    (measurable_weightAll β) (mass_nonneg hα hβ ha ha1) (massTop_nonneg hα hβ zero_lt_one)
    ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ ha ha1))
    ((lintegral_indicator measurableSet_Ioi _).symm.trans (lintegral_weightTop hα hβ zero_lt_one)) q hq
  obtain ⟨U,L,hu,hn,hs,he,hl⟩ := h
  refine ⟨U,L,hu,hn,hs,he,?_⟩
  filter_upwards [hl] with ω e
  rw [e,add_comm ((N ω).restrict _), restrict_markSet_Ioi_add ha1, mass_add_massTop,
    ← cutoffSolTop_eq_restrict]

end StablePAM
