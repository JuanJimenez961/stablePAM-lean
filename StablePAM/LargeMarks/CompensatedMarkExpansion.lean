import StablePAM.LargeMarks.SignedRecursion

/-! Lemma 2.5 on the original Poisson noise, for finite and infinite upper cutoffs. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b cs cl : ℝ} {J : Set ℝ}

/-- The same signed coefficient field serves at deterministic endpoints and at
the integration points. Both parts of each compensated integral are integrable. -/
def HasCompensatedMarkExpansion (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β a cs cl : ℝ) (J : Set ℝ) (q : ℝ × (Fin d → ℝ)) (f : Ω → ℝ) : Prop :=
  let small := fun ω => (N ω).restrict (markSet (Ioc a 1))
  let big := fun ω => (N ω).restrict (markSet J)
  let V := fun ω => signedLargeTerm heat (weightAll β) (fun _ => 1) cs (small ω) (big ω) cl
  let Z := fun ω => solK heat (weightAll β) cs (small ω)
  let μ := (intensity d α).restrict (markSet J)
  (∀ ω, V ω 0 q = (sol heat (weightAll β) 0 (fun _ => 1) cs (small ω) q).toReal) ∧
  (∀ᵐ ω ∂P, ∀ k, let G := fun z : Atom (Fin d → ℝ) =>
      (mediumWeight (Z ω) (weightAll β) q z).toReal * V ω k (z.1,z.2.1)
    Integrable G (big ω) ∧ Integrable G μ ∧ V ω (k+1) q = (∫ z, G z ∂big ω) - ∫ z, G z ∂μ) ∧
  ∃ (v : ℕ → Lp ℝ 1 P) (u : Lp ℝ 1 P), (∀ k, ∀ᵐ ω ∂P, v k ω = V ω k q) ∧
    Summable (fun k => ‖v k‖) ∧ HasSum v u ∧ ∀ᵐ ω ∂P, u ω = f ω

private theorem compensatedExpansion_of_positive (hN : SatisfiesMecke N P (intensity d α))
    (hJ : MeasurableSet J) (hd : Disjoint (Ioc a 1) J) (hcs : 0 ≤ cs) (hcl : 0 ≤ cl)
    (hs : ∫⁻ z in Ioc a 1, weightAll β z ∂levyMeasure α = ENNReal.ofReal cs)
    (hl : ∫⁻ z in J, weightAll β z ∂levyMeasure α = ENNReal.ofReal cl)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) {f : Ω → ℝ} (H : HasLargeMarkExpansion N P β a cs cl J q f) :
    HasCompensatedMarkExpansion N P α β a cs cl J q f := by
  let A := markSet (X := Fin d → ℝ) (Ioc a 1)
  let B := markSet (X := Fin d → ℝ) J
  let G := fun k (ω : Ω) => largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs
    ((N ω).restrict A) ((N ω).restrict B) k q
  have hG (k) : Measurable (G k) := measurable_largePositiveTerm_two heat (weightAll β) 0 (fun _ => 1)
    measurable_heat (measurable_weightAll _) measurable_const cs
    (N.restrict (measurableSet_markSet measurableSet_Ioc)) (N.restrict (measurableSet_markSet hJ)) k q
  have he (k) := lintegral_largePositiveTerm_bands hN measurableSet_Ioc hJ hd (measurable_weightAll β)
    (isHarmonic_one 0) hcs hcl hs hl k q hq
  have hf (k) : ∀ᵐ ω ∂P, G k ω ≠ ∞ := by
    apply (ae_lt_top (hG k) ?_).mono fun _ h => h.ne
    exact (he k).trans_ne (by rw [mul_one]; exact ENNReal.ofReal_ne_top)
  refine ⟨?_,?_,?_⟩
  · intro ω
    simp [signedLargeTerm,timeFactor,largePositiveTerm_zero]
  · filter_upwards [ae_all_iff.mpr hf] with ω h
    intro k
    have e := signedLargeTerm_recursion heat (weightAll β) (fun _ => 1) cs
      ((N ω).restrict A) ((N ω).restrict B) isTransitionDensity_heat (measurable_weightAll β) (isHarmonic_one 0)
      hcl hl q hq h k
    simpa only [intensity_restrict_markSet] using e
  · obtain ⟨U,L,hU,_,hS,hL,hf⟩ := H
    refine ⟨compensatedCoefficient (cl*q.1) U,L,?_,hS,hL,hf⟩
    intro k
    let c := fun ij : ℕ × ℕ => (-(cl*q.1))^ij.1 / (ij.1.factorial:ℝ)
    have hs' (ij : ℕ × ℕ) := Lp.coeFn_smul (c ij) (U ij.2)
    have heval := Lp.coeFn_fun_finsetSum (Finset.antidiagonal k) (fun ij : ℕ × ℕ => c ij • U ij.2)
    filter_upwards [heval,ae_all_iff.mpr hs',ae_all_iff.mpr hU] with ω heval hsm hup
    change (∑ ij ∈ Finset.antidiagonal k, c ij • U ij.2) ω = _
    rw [heval]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [hsm ij,Pi.smul_apply,smul_eq_mul,hup,ENNReal.toReal_mul,timeFactor,max_eq_left hq,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hq _) (Nat.cast_nonneg _))]
    dsimp only [c]
    rw [show -(cl*q.1) = (-cl)*q.1 by ring,mul_pow]
    ring

theorem cutoffSol_compensated_mark_expansion (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    HasCompensatedMarkExpansion N P α β a (mass α β a 1) (mass α β 1 b) (Ioc 1 b) q
      (fun ω => (cutoffSol α β a b (N ω) q).toReal) :=
  compensatedExpansion_of_positive hN measurableSet_Ioc (Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'.1)
    (mass_nonneg hα hβ ha ha1) (mass_nonneg hα hβ zero_lt_one hb)
    ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ ha ha1))
    ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ zero_lt_one hb))
    q hq (cutoffSol_large_mark_expansion hN hα hβ ha ha1 hb q hq)

theorem cutoffSolTop_compensated_mark_expansion (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    HasCompensatedMarkExpansion N P α β a (mass α β a 1) (massTop α β 1) (Ioi 1) q
      (fun ω => (cutoffSolTop α β a (N ω) q).toReal) :=
  compensatedExpansion_of_positive (J := Ioi (1:ℝ)) hN measurableSet_Ioi (Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h')
    (mass_nonneg hα hβ ha ha1) (massTop_nonneg hα hβ zero_lt_one)
    ((lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ ha ha1))
    ((lintegral_indicator measurableSet_Ioi _).symm.trans (lintegral_weightTop hα hβ zero_lt_one))
    q hq (cutoffSolTop_large_mark_expansion hN hα hβ ha ha1 q hq)
end StablePAM
