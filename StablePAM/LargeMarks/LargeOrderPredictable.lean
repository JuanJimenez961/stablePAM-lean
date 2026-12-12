import StablePAM.LargeMarks.LargeFirstIntegrand
import StablePAM.LargeMarks.LargeFirstHeat

/-! The predictable signed large-mark coefficients with a fixed small medium. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM
private abbrev Pt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

noncomputable abbrev largeOrderCoefficient (β cs cl : ℝ) (m n : Measure (At d)) (k : ℕ) (q : Pt d) : ℝ :=
  signedLargeTerm heat (weightAll β) (fun _ => 1) cs m n cl k q

noncomputable def largeOrderIntegrand (β cs cl : ℝ) (k : ℕ) (q : Pt d)
    (z : At d) (m n : Measure (At d)) : ℝ :=
  (mediumWeight (solK heat (weightAll β) cs m) (weightAll β) q z).toReal *
    largeOrderCoefficient β cs cl m n k (z.1,z.2.1)

theorem measurable_largeOrderPositive_kernel (β cs : ℝ) (M N : Kernel Ω (At d)) [IsSFiniteKernel M] [IsSFiniteKernel N]
    (j : ℕ) : Measurable (fun v : Pt d × Ω => largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs (M v.2) (N v.2) j v.1) := by
  unfold largePositiveTerm
  have hd : Measurable (fun v : Pt d × Ω => ENNReal.ofReal (Real.exp (-(cs*(v.1.1-0))))) := by fun_prop
  exact hd.mul (Measurable.tsum (fun k => measurable_chain₂_two_kernels heat (weightAll β) 0 (fun _ => 1)
    measurable_heat (measurable_weightAll β) measurable_const M N k j))

theorem measurable_largeOrderCoefficient_kernel (β cs cl : ℝ) (M N : Kernel Ω (At d))
    [IsSFiniteKernel M] [IsSFiniteKernel N] (k : ℕ) :
    Measurable (fun v : Pt d × Ω => largeOrderCoefficient β cs cl (M v.2) (N v.2) k v.1) := by
  unfold largeOrderCoefficient signedLargeTerm
  exact Finset.measurable_sum _ (fun ij _ => measurable_const.mul
    ((((measurable_timeFactor ij.1).comp (measurable_fst.comp measurable_fst)).mul
      (measurable_largeOrderPositive_kernel β cs M N ij.2)).ennreal_toReal))

attribute [local irreducible] solK signedLargeTerm largePositiveTerm

theorem measurable_largeOrderIntegrand_kernel (β cs cl : ℝ) (k : ℕ) (q : Pt d)
    (M N : Kernel Ω (At d)) [IsSFiniteKernel M] [IsSFiniteKernel N] :
    Measurable (fun v : At d × Ω => largeOrderIntegrand β cs cl k q v.1 (M v.2) (N v.2)) := by
  let Z := fun v : At d × Ω => solK heat (weightAll β) cs (M v.2) (v.1.1,v.1.2.1) q
  have mZ : Measurable Z := (measurable_solK_kernel heat (weightAll β) measurable_heat (measurable_weightAll β) cs M).comp
    (show Measurable (fun v : At d × Ω => (((v.1.1,v.1.2.1),q),v.2)) by fun_prop)
  have mt : Measurable (fun v : At d × Ω => v.1.1) := by fun_prop
  have mw : Measurable (fun v : At d × Ω => mediumWeight (solK heat (weightAll β) cs (M v.2)) (weightAll β) q v.1) :=
    Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) mt).inter (measurableSet_lt mt (measurable_const (a := q.1))))
      (((measurable_weightAll β).comp (by fun_prop : Measurable (fun v : At d × Ω => v.1.2.2))).mul mZ)
      (measurable_const (a := (0:ℝ≥0∞)))
  exact mw.ennreal_toReal.mul ((measurable_largeOrderCoefficient_kernel β cs cl M N k).comp
    (show Measurable (fun v : At d × Ω => ((v.1.1,v.1.2.1),v.2)) by fun_prop))

theorem largeOrderCoefficient_add_dirac (β cs cl : ℝ) (m n : Measure (At d)) (k : ℕ) (q : Pt d) (z : At d)
    (hz : q.1≤z.1) : largeOrderCoefficient β cs cl m (n+Measure.dirac z) k q =
      largeOrderCoefficient β cs cl m n k q := by
  simp only [largeOrderCoefficient,signedLargeTerm,largePositiveTerm,chain₂_add_dirac heat (weightAll β) 0 (fun _ => 1) m n z _ _ q hz]

theorem predictable_largeOrderIntegrand (β cs cl : ℝ) (k : ℕ) (q : Pt d) (m : Measure (At d)) :
    IsPredictableFun (fun z n => largeOrderIntegrand β cs cl k q z m n) := by
  intro z e n he
  exact congrArg (_ * ·) (largeOrderCoefficient_add_dirac β cs cl m n k (z.1,z.2.1) e he)

end StablePAM
