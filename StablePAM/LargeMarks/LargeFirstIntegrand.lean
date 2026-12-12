import StablePAM.LargeMarks.CompensatedMarkExpansion

/-! The first signed large-mark coefficient in the small-mark medium. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM
private abbrev Pt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (At d)} [IsSFiniteKernel N] {α β a b cs cl : ℝ} {J : Set ℝ}

/-- The initial field up to the integration point, times its propagation to
the endpoint, in the fixed small-mark configuration. -/
noncomputable def largeFirstIntegrand (β cs : ℝ) (m : Measure (At d)) (q : Pt d) (z : At d) : ℝ :=
  (mediumWeight (solK heat (weightAll β) cs m) (weightAll β) q z).toReal *
    (sol heat (weightAll β) 0 (fun _ => 1) cs m (z.1,z.2.1)).toReal

/-- Joint measurability in the endpoint, insertion atom and small noise on
every s-finite kernel of small configurations. -/
theorem measurable_largeFirstIntegrand_endpoint_kernel (β cs : ℝ) (K : Kernel Ω (At d)) [IsSFiniteKernel K] :
    Measurable (fun v : (Pt d × At d) × Ω => largeFirstIntegrand β cs (K v.2) v.1.1 v.1.2) := by
  have hm := measurable_weightAll β
  have hZ := (measurable_solK_kernel heat (weightAll β) measurable_heat hm cs K).comp
    (show Measurable (fun v : (Pt d × At d) × Ω => (((v.1.2.1,v.1.2.2.1),v.1.1),v.2)) by fun_prop)
  have hU := (measurable_sol_kernel heat (weightAll β) 0 (fun _ => 1) measurable_heat hm measurable_const cs K).comp
    (show Measurable (fun v : (Pt d × At d) × Ω => ((v.1.2.1,v.1.2.2.1),v.2)) by fun_prop)
  have hW : Measurable (fun v : (Pt d × At d) × Ω =>
      mediumWeight (solK heat (weightAll β) cs (K v.2)) (weightAll β) v.1.1 v.1.2) := by
    unfold mediumWeight
    have hτ : Measurable (fun v : (Pt d × At d) × Ω => v.1.2.1) := by fun_prop
    have hT : Measurable (fun v : (Pt d × At d) × Ω => v.1.1.1) := by fun_prop
    apply Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hτ).inter (measurableSet_lt hτ hT))
    · exact (hm.comp (by fun_prop : Measurable (fun v : (Pt d × At d) × Ω => v.1.2.2.2))).mul hZ
    · exact measurable_const
  exact hW.ennreal_toReal.mul hU.ennreal_toReal

attribute [local irreducible] largeFirstIntegrand

theorem measurable_largeFirstIntegrand_kernel (β cs : ℝ) (K : Kernel Ω (At d)) [IsSFiniteKernel K] (q : Pt d) :
    Measurable (fun v : Ω × At d => largeFirstIntegrand β cs (K v.1) q v.2) :=
  (measurable_largeFirstIntegrand_endpoint_kernel β cs K).comp
    (show Measurable (fun v : Ω × At d => ((q,v.2),v.1)) by fun_prop)

theorem measurable_largeFirstIntegrand_restrict (N : Kernel Ω (At d)) [IsSFiniteKernel N] (β cs a : ℝ) :
    Measurable (fun v : (Pt d × At d) × Ω =>
      largeFirstIntegrand β cs ((N v.2).restrict (markSet (Ioc a 1))) v.1.1 v.1.2) :=
  measurable_largeFirstIntegrand_endpoint_kernel β cs (N.restrict (measurableSet_markSet measurableSet_Ioc))

/-- A measurable representative on the full space of configurations. -/
noncomputable def largeFirstIntegrandVersion (α β a : ℝ) (m : Measure (At d)) (q : Pt d) (z : At d) : ℝ :=
  largeFirstIntegrand β (mass α β a 1) (finitize ((intensity d α).restrict (markSet (Ioc a 1))) m) q z

theorem measurable_largeFirstIntegrandVersion (α β a : ℝ) (q : Pt d) :
    Measurable (fun v : Measure (At d) × At d => largeFirstIntegrandVersion α β a v.1 q v.2) := by
  exact measurable_largeFirstIntegrand_kernel β (mass α β a 1)
    (finitize ((intensity d α).restrict (markSet (Ioc a 1)))) q

attribute [local irreducible] finitize largeFirstIntegrandVersion

/-- Measurability on insertion-atom times configuration, directly in the
form used when freezing the small-mark noise. -/
theorem measurable_largeFirstIntegrand_finitize (α β a : ℝ) (q : Pt d) :
    Measurable (fun v : At d × Measure (At d) => largeFirstIntegrand β (mass α β a 1)
      (finitize ((intensity d α).restrict (markSet (Ioc a 1))) v.2) q v.1) := by
  have h : Measurable ((fun w : Measure (At d) × At d => largeFirstIntegrandVersion α β a w.1 q w.2) ∘ Prod.swap) :=
    (measurable_largeFirstIntegrandVersion α β a q).comp measurable_swap
  simpa only [Function.comp_def,Prod.swap,largeFirstIntegrandVersion] using h

theorem ae_largeFirstIntegrandVersion_eq (hN : SatisfiesMecke N P (intensity d α)) (β a : ℝ) :
    ∀ᵐ ω ∂P, ∀ q z, largeFirstIntegrandVersion α β a ((N ω).restrict (markSet (Ioc a 1))) q z =
      largeFirstIntegrand β (mass α β a 1) ((N ω).restrict (markSet (Ioc a 1))) q z := by
  have h := ae_finitize_eq (satisfiesMecke_restrict hN (measurableSet_markSet (measurableSet_Ioc (a := a) (b := 1))))
  simp only [Kernel.restrict_apply] at h
  filter_upwards [h] with ω he
  simp only [largeFirstIntegrandVersion,he,implies_true]

/-- Specializing the compensated expansion to order one identifies the two
absolutely integrable terms pathwise. -/
theorem HasCompensatedMarkExpansion.first {q : Pt d} {f : Ω → ℝ}
    (H : HasCompensatedMarkExpansion N P α β a cs cl J q f) :
    ∀ᵐ ω ∂P, let m := (N ω).restrict (markSet (Ioc a 1))
      let n := (N ω).restrict (markSet J)
      let μ := (intensity d α).restrict (markSet J)
      let F := largeFirstIntegrand β cs m q
      Integrable F n ∧ Integrable F μ ∧
        signedLargeTerm heat (weightAll β) (fun _ => 1) cs m n cl 1 q = (∫ z, F z ∂n) - ∫ z, F z ∂μ := by
  filter_upwards [H.2.1] with ω h
  unfold largeFirstIntegrand
  have h₀ := h 0
  simpa only [Nat.zero_add,largeFirstIntegrand,signedLargeTerm,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton,pow_zero,one_mul,timeFactor,Nat.factorial_zero,Nat.cast_one,div_one,
    ENNReal.ofReal_one,largePositiveTerm_zero] using h₀

/-- The order-one compensated coefficient for the finite large band (1,b]. -/
theorem ae_signedLargeTerm_one_Ioc (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤1) (hb : 1≤b) (q : Pt d) (hq : 0≤q.1) :
    ∀ᵐ ω ∂P, let m := (N ω).restrict (markSet (Ioc a 1))
      let n := (N ω).restrict (markSet (Ioc 1 b))
      let μ := (intensity d α).restrict (markSet (Ioc 1 b))
      let F := largeFirstIntegrand β (mass α β a 1) m q
      Integrable F n ∧ Integrable F μ ∧ signedLargeTerm heat (weightAll β) (fun _ => 1)
        (mass α β a 1) m n (mass α β 1 b) 1 q = (∫ z, F z ∂n) - ∫ z, F z ∂μ :=
  (cutoffSol_compensated_mark_expansion hN hα hβ ha ha1 hb q hq).first

/-- The same pathwise identification for the infinite upper mark band. -/
theorem ae_signedLargeTerm_one_Ioi (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤1) (q : Pt d) (hq : 0≤q.1) :
    ∀ᵐ ω ∂P, let m := (N ω).restrict (markSet (Ioc a 1))
      let n := (N ω).restrict (markSet (Ioi 1))
      let μ := (intensity d α).restrict (markSet (Ioi 1))
      let F := largeFirstIntegrand β (mass α β a 1) m q
      Integrable F n ∧ Integrable F μ ∧ signedLargeTerm heat (weightAll β) (fun _ => 1)
        (mass α β a 1) m n (massTop α β 1) 1 q = (∫ z, F z ∂n) - ∫ z, F z ∂μ :=
  (cutoffSolTop_compensated_mark_expansion hN hα hβ ha ha1 q hq).first

end StablePAM
