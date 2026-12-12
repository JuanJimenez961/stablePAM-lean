import StablePAM.Comparison.UsualCutoffMartingale
import StablePAM.Comparison.RetainedCutoffM

/-! Time slices of the Poisson configuration, and the jumps of the compensated window process. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

private abbrev spacePoint (d : ℕ) := Atom (Fin d → ℝ)

/-- For each deterministic time almost surely there is no atom at that time. -/
theorem ae_noise_time_slice_zero (hN : SatisfiesMecke N P (intensity d α)) (s : ℝ) :
    ∀ᵐ ω ∂P, N ω {p | p.1 = s} = 0 := by
  have hS : MeasurableSet {p : spacePoint d | p.1 = s} := measurableSet_eq_fun measurable_fst measurable_const
  apply (lintegral_eq_zero_iff (N.measurable_coe hS)).mp
  rw [lintegral_count hN hS,time_slice_null,zero_mul]

private lemma slice_meas {S : Type*} [MeasurableSpace S] (L : Kernel S (spacePoint d)) [IsSFiniteKernel L]
    (f : S → spacePoint d) (hf : Measurable f) :
    Measurable (fun v => L v {z | z.1 = (f v).1 ∧ z ≠ f v}) ∧
      Measurable (fun v => L v {f v}) := by
  have g : Measurable (fun v : S × spacePoint d => f v.1) := hf.comp measurable_fst
  have b := measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_fst.comp g)
  have c := measurableSet_eq_fun (measurable_snd : Measurable (Prod.snd : S × spacePoint d → _)) g
  exact ⟨Kernel.measurable_kernel_prodMk_left (κ := L) (b.inter c.compl),
    Kernel.measurable_kernel_prodMk_left (κ := L) c⟩

/-- At configuration-almost every Poisson point, the whole time slice consists
of a single unit atom. The sample-null set is common to the points. -/
theorem ae_noise_restrict_own_time (hN : SatisfiesMecke N P (intensity d α)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, (N ω).restrict {z | z.1 = p.1} = Measure.dirac p := by
  classical
  let good := fun (p : (spacePoint d)) (m : Measure (spacePoint d)) => m {z | z.1 = p.1 ∧ z ≠ p} = 0 ∧ m {p} = 1
  let f := fun p m => if good p m then (0:ℝ≥0∞) else 1
  have hme (L : Kernel ((spacePoint d) × Ω) (spacePoint d)) [IsSFiniteKernel L] :
      Measurable fun v : (spacePoint d) × Ω => f v.1 (L v) := by
    have h := slice_meas L _ measurable_fst
    exact Measurable.ite ((measurableSet_eq_fun h.1 measurable_const).inter
      (measurableSet_eq_fun h.2 measurable_const)) measurable_const measurable_const
  let K : Kernel (spacePoint d × Ω) (spacePoint d) := N.comap Prod.snd (measurable_snd (α := (spacePoint d)))
  let D : Kernel (spacePoint d × Ω) (spacePoint d) := Kernel.deterministic (Prod.fst : (spacePoint d) × Ω → (spacePoint d)) measurable_fst
  have h1 : Measurable fun v : (spacePoint d) × Ω => f v.1 (N v.2) := hme K
  have h2 : Measurable fun v : (spacePoint d) × Ω => f v.1 (N v.2 + Measure.dirac v.1) := hme (K+D)
  have h := hN.mecke f h1 h2
  have hz (p : (spacePoint d)) : ∫⁻ ω, f p (N ω + Measure.dirac p) ∂P = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_noise_time_slice_zero hN p.1] with ω he
    have hbad : N ω {z | z.1 = p.1 ∧ z ≠ p} = 0 := measure_mono_null (fun _ hz => hz.1) he
    have hpt : N ω {p} = 0 := measure_mono_null (singleton_subset_iff.mpr rfl) he
    have hB : MeasurableSet {z : (spacePoint d) | z.1 = p.1 ∧ z ≠ p} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter (measurableSet_singleton p).compl
    simp [f,good,Measure.add_apply,hbad,hpt,Measure.dirac_apply' _ hB]
  simp_rw [hz,lintegral_zero] at h
  have h3 := (lintegral_eq_zero_iff (h1.comp measurable_swap).lintegral_kernel_prod_right').mp h
  filter_upwards [h3] with ω hw
  have h4 := (lintegral_eq_zero_iff (h1.comp (measurable_id.prodMk measurable_const))).mp hw
  filter_upwards [h4] with p hp
  have e : good p (N ω) := by simpa [f] using hp
  have es : {z : (spacePoint d) | z.1 = p.1} =ᵐ[N ω] ({p} : Set (spacePoint d)) := by
    have ev := measure_eq_zero_iff_ae_notMem.mp e.1
    filter_upwards [ev] with z hz
    change z.1 = p.1 ↔ z = p
    grind
  rw [Measure.restrict_congr_set es,Measure.restrict_singleton,e.2,one_smul]

end StablePAM.SectionFour
