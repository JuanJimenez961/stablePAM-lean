import StablePAM.LargeMarks.LargeFirstFreeze
import StablePAM.Solution.Version

/-! Conditional moment estimates for signed recursions in a frozen environment. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
namespace StablePAM

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ] {A B : Set (Atom X)} {p : ℝ}

/-- A raw integrand depending on the past of the integrating noise only needs
to be jointly measurable after finitizing the configuration. This applies for
each fixed small environment. -/
theorem lintegral_compInt_rpow_le_finitize (hN : SatisfiesMecke N P μ)
    (G : Atom X → Measure (Atom X) → ℝ)
    (hG : Measurable (fun u : Atom X × Measure (Atom X) => G u.1 (finitize μ u.2)))
    (hpred : IsPredictableFun G)
    (hint : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P) ≠ ∞) (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (poissonMomentCost p) *
      ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P := by
  let H := fun z m => G z (finitize μ m)
  have pr : IsPredictableFun H := by
    intro z x m hz
    obtain ⟨D,hD,he⟩ := finitize_add_dirac μ m x
    dsimp only [H]
    rw [he]
    rcases hD with rfl | rfl
    · rw [add_zero]
    · exact hpred z x _ hz
  have h1 : (∫⁻ ω, ∫⁻ z, ‖H z (N ω)‖ₑ ∂μ ∂P) = ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_finitize_eq hN] with ω hh
    simp only [H,hh]
  have L := lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    MeasurableSet.univ (G := H) hG (by simp) pr (h1.trans_ne hint) hp hp2
  have e1 : (∫⁻ ω, ‖compInt H μ (N ω)‖ₑ ^ p ∂P) = ∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ p ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_finitize_eq hN] with ω hh
    simp only [compInt,H,hh]
  have ep : (∫⁻ ω, ∫⁻ z, ‖H z (N ω)‖ₑ ^ p ∂μ ∂P) = ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_finitize_eq hN] with ω hh
    simp only [H,hh]
  rwa [e1,ep] at L

/-- Given the small configuration, only predictability in the large configuration
enters the compensated integral bound. This conditional statement does not
average away the small environment. -/
theorem ae_frozen_predictable_compInt_rpow_le (hN : SatisfiesMecke N P μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : Atom X → Measure (Atom X) → Measure (Atom X) → ℝ)
    (hF : Measurable (fun v : Atom X × Measure (Atom X) × Measure (Atom X) =>
      F v.1 (finitize (μ.restrict A) v.2.1) (finitize (μ.restrict B) v.2.2)))
    (hpred : ∀ m, IsPredictableFun (fun z n => F z m n))
    (hint : ∀ᵐ v ∂P, (∫⁻ u, ∫⁻ z, ‖F z ((N v).restrict A) ((N u).restrict B)‖ₑ ∂μ.restrict B ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    ∀ᵐ v ∂P, (∫⁻ u, ‖compInt (fun z n => F z ((N v).restrict A) n) (μ.restrict B) ((N u).restrict B)‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) *
        ∫⁻ u, ∫⁻ z, ‖F z ((N v).restrict A) ((N u).restrict B)‖ₑ ^ p ∂μ.restrict B ∂P := by
  have ea := ae_finitize_eq (satisfiesMecke_restrict hN hA)
  simp only [Kernel.restrict_apply] at ea
  filter_upwards [ea,hint] with v hv hi
  apply lintegral_compInt_rpow_le_finitize (satisfiesMecke_restrict hN hB)
    (fun z n => F z ((N v).restrict A) n) _ (hpred _) hi hp hp2
  have h := hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
    Measurable (fun u : Atom X × Measure (Atom X) => (u.1,(N v).restrict A,u.2)))
  simpa only [Function.comp_def,hv] using h

/-- Weighted one-step inequality on the original joint noise. The weight may
depend on the entire frozen environment. The annealed first-moment hypothesis
is imposed on the original configuration and transferred to almost every section. -/
theorem lintegral_weighted_frozen_predictable_compInt_rpow_le (hN : SatisfiesMecke N P μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (F : Atom X → Measure (Atom X) → Measure (Atom X) → ℝ)
    (hF : Measurable (fun v : Atom X × Measure (Atom X) × Measure (Atom X) =>
      F v.1 (finitize (μ.restrict A) v.2.1) (finitize (μ.restrict B) v.2.2)))
    (hpred : ∀ m, IsPredictableFun (fun z n => F z m n))
    (W : Measure (Atom X) → ℝ≥0∞)
    (hW : Measurable (fun m => W (finitize (μ.restrict A) m)))
    (hWfin : ∀ m, W m ≠ ∞)
    (hint : (∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A) ((N ω).restrict B)‖ₑ ∂μ.restrict B ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, W ((N ω).restrict A) * ‖compInt (fun z n => F z ((N ω).restrict A) n)
      (μ.restrict B) ((N ω).restrict B)‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) *
        ∫⁻ ω, W ((N ω).restrict A) *
          (∫⁻ z, ‖F z ((N ω).restrict A) ((N ω).restrict B)‖ₑ ^ p ∂μ.restrict B) ∂P := by
  let M := Measure (Atom X)
  let a := fun ω => (N ω).restrict A
  let b := fun ω => (N ω).restrict B
  let fa := finitize (μ.restrict A)
  let fb := finitize (μ.restrict B)
  have ma : Measurable a := (measurable_restrict_measure hA).comp N.measurable
  have mb : Measurable b := (measurable_restrict_measure hB).comp N.measurable
  let E := fun (r : ℝ) (m n : M) => ∫⁻ z, ‖F z m n‖ₑ ^ r ∂μ.restrict B
  let J := fun m n : M => ‖compInt (fun z c => F z m c) (μ.restrict B) n‖ₑ ^ p
  have mG : Measurable (fun v : (M × M) × Atom X => F v.2 (fa v.1.1) (fb v.1.2)) :=
    hF.comp measurable_swap
  have mE (r : ℝ) : Measurable (fun v : M × M => E r (fa v.1) (fb v.2)) :=
    (mG.eNorm.pow_const r).lintegral_prod_right' (ν := μ.restrict B)
  let K : Kernel (M × M) (Atom X) := fb.comap Prod.snd measurable_snd
  have mJ : Measurable (fun v : M × M => J (fa v.1) (fb v.2)) := by
    have hl := mG.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
    have hr := mG.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const (M × M) (μ.restrict B))
    exact (hl.measurable.sub hr.measurable).eNorm.pow_const p
  have ea := ae_finitize_eq (satisfiesMecke_restrict hN hA)
  have eb := ae_finitize_eq (satisfiesMecke_restrict hN hB)
  change ∀ᵐ v ∂P, fa (a v) = a v at ea
  change ∀ᵐ u ∂P, fb (b u) = b u at eb
  have htrans := lintegral_pair_restrict_finitize hN hA hB hd (E 1) (mE 1)
  have hf1 : (∫⁻ v, ∫⁻ u, E 1 (a v) (b u) ∂P ∂P) ≠ ∞ := htrans.symm.trans_ne (by
    simpa only [E,ENNReal.rpow_one] using hint)
  have hc : AEMeasurable (fun v => ∫⁻ u, E 1 (a v) (b u) ∂P) P := by
    have mh := (mE 1).comp ((ma.comp (measurable_fst (β := Ω))).prodMk (mb.comp (measurable_snd (α := Ω))))
    apply (mh.lintegral_prod_right' (ν := P)).aemeasurable.congr
    filter_upwards [ea] with v hv
    apply lintegral_congr_ae
    filter_upwards [eb] with u hu
    change E 1 (fa (a v)) (fb (b u)) = E 1 (a v) (b u)
    rw [hv,hu]
  have hinner : ∀ᵐ v ∂P, (∫⁻ u, ∫⁻ z, ‖F z ((N v).restrict A) ((N u).restrict B)‖ₑ ∂μ.restrict B ∂P) ≠ ∞ := by
    simpa only [E,ENNReal.rpow_one,a,b] using (ae_lt_top' hc hf1).mono (fun _ h => h.ne)
  have H := ae_frozen_predictable_compInt_rpow_le hN hA hB F hF hpred hinner hp hp2
  have trJ := lintegral_pair_restrict_finitize hN hA hB hd (fun m n => W m*J m n)
    ((hW.comp measurable_fst).mul mJ)
  have trE := lintegral_pair_restrict_finitize hN hA hB hd (fun m n => W m*E p m n)
    ((hW.comp measurable_fst).mul (mE p))
  change (∫⁻ ω, W (a ω)*J (a ω) (b ω) ∂P) ≤ _ * ∫⁻ ω, W (a ω)*E p (a ω) (b ω) ∂P
  rw [trJ,trE,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [H] with v hv
  rw [lintegral_const_mul' _ _ (hWfin _),lintegral_const_mul' _ _ (hWfin _),mul_left_comm]
  exact mul_le_mul' le_rfl hv

/-- Unweighted original-noise estimate with arbitrary dependence on the small
environment and predictable dependence on the large noise. -/
theorem lintegral_frozen_predictable_compInt_rpow_le (hN : SatisfiesMecke N P μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (F : Atom X → Measure (Atom X) → Measure (Atom X) → ℝ)
    (hF : Measurable (fun v : Atom X × Measure (Atom X) × Measure (Atom X) =>
      F v.1 (finitize (μ.restrict A) v.2.1) (finitize (μ.restrict B) v.2.2)))
    (hpred : ∀ m, IsPredictableFun (fun z n => F z m n))
    (hint : (∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A) ((N ω).restrict B)‖ₑ ∂μ.restrict B ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ‖compInt (fun z n => F z ((N ω).restrict A) n)
      (μ.restrict B) ((N ω).restrict B)‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) *
        ∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A) ((N ω).restrict B)‖ₑ ^ p ∂μ.restrict B ∂P := by
  simpa only [one_mul] using lintegral_weighted_frozen_predictable_compInt_rpow_le
    hN hA hB hd F hF hpred (fun _ => 1) measurable_const (by simp) hint hp hp2

end StablePAM
