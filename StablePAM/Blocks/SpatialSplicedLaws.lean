import StablePAM.Blocks.SpatialIndependentBlocks
import StablePAM.Blocks.SpatialSplicedGeometry

/-! Laws of the whole solution field and of the sum of the occupied block masses. -/
open MeasureTheory ProbabilityTheory Set
namespace StablePAM

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α β t R b L : ℝ}

private lemma measurable_solutionField : Measurable fun m : Measure (Atom (Fin d → ℝ)) =>
    fun q => uStar α β m q :=
  Measurable.of_eval fun _ => (measurable_uStar α β).comp (measurable_const.prodMk measurable_id)

/-- Independence of the solution fields as random elements with the product σ-algebra
on all space-time evaluations. -/
theorem iIndepFun_solutionField {J : Type*} (K : J → Kernel Ω (Atom (Fin d → ℝ)))
    (hi : iIndepFun (fun j ω => K j ω) P) :
    iIndepFun (fun j ω q => uStar α β (K j ω) q) P :=
  hi.comp (fun _ m q => uStar α β m q) (fun _ => measurable_solutionField)

/-- Equality of the joint law of all evaluations of the solution field. -/
theorem map_solutionField_eq_of_mecke {K : Kernel Ω' (Atom (Fin d → ℝ))}
    (hK : SatisfiesMecke K P' (intensity d α)) (hN : SatisfiesMecke N P (intensity d α)) :
    P'.map (fun ω q => uStar α β (K ω) q) = P.map (fun ω q => uStar α β (N ω) q) :=
  map_comp_eq_of_satisfiesMecke hK hN measurable_solutionField

private noncomputable def blockObservable (α β t R b L : ℝ) (i : Fin d → ℤ)
    (m : Measure (Atom (Fin d → ℝ))) : ℝ :=
  ∫ x in spatialBlockWindow d R ∩ spatialBlockCore b L i,
    (R^(-(d:ℝ)/α)/β)*(uStar α β m (t,x)-1)

private lemma measurable_blockObservable (i : Fin d → ℤ) :
    Measurable (blockObservable α β t R b L i) := by
  have h := (measurable_uStar α β (d := d)).comp
    (show Measurable (fun v : Measure (Atom (Fin d → ℝ)) × (Fin d → ℝ) => ((t,v.2),v.1)) from
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  exact (measurable_const.mul (h.sub measurable_const)).stronglyMeasurable.integral_prod_right'.measurable

/-- Omitting the grid indices with empty clipped core preserves the samplewise sum. -/
theorem sum_spatialBlockMass_occupied (K : (Fin d → ℤ) → Kernel Ω (Atom (Fin d → ℝ))) (ω : Ω) :
    ∑ i ∈ spatialOccupiedBlocks d R b L, spatialBlockMass (K i) α β t R b L i ω =
      ∑ i : ↥(spatialBlockIndices d R b), spatialBlockMass (K i.val) α β t R b L i.val ω := by
  classical
  rw [Finset.sum_coe_sort (spatialBlockIndices d R b) (fun i => spatialBlockMass (K i) α β t R b L i ω)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi he
  have hn : ¬ (spatialBlockWindow d R ∩ spatialBlockCore b L i).Nonempty := by
    intro h
    exact he (Finset.mem_filter.mpr ⟨hi,h⟩)
  simp [spatialBlockMass, Set.not_nonempty_iff_eq_empty.mp hn]

/-- The actual sum of mutually independent block masses has the independent sum law
built from the original field, including boundary blocks clipped by the window. -/
theorem map_spatialOccupiedBlockSum (K : (Fin d → ℤ) → Kernel Ω' (Atom (Fin d → ℝ)))
    (hN : SatisfiesMecke N P (intensity d α)) (hK : ∀ i, SatisfiesMecke (K i) P' (intensity d α))
    (hi : iIndepFun (fun i ω => K i ω) P') :
    P'.map (fun ω => ∑ i ∈ spatialOccupiedBlocks d R b L, spatialBlockMass (K i) α β t R b L i ω) =
      spatialIndependentSumLaw N P α β t R b L := by
  classical
  let J := ↥(spatialBlockIndices d R b)
  let X (i : J) := spatialBlockMass (K i.val) α β t R b L i.val
  have hm (i : J) : Measurable (X i) :=
    (measurable_blockObservable i.val).comp (K i.val).measurable
  have hI : iIndepFun X P' := (hi.precomp (g := ((↑) : J → (Fin d → ℤ))) Subtype.val_injective).comp
    (fun i => blockObservable α β t R b L i.val) (fun i => measurable_blockObservable i.val)
  have he (i : J) : P'.map (X i) = P.map (spatialBlockMass N α β t R b L i.val) :=
    map_comp_eq_of_satisfiesMecke (hK i.val) hN (measurable_blockObservable i.val)
  simp_rw [sum_spatialBlockMass_occupied K]
  unfold spatialIndependentSumLaw independentBlockSumLaw
  rw [← show (fun i : J => P'.map (X i)) = _ from funext he,
    ← hI.map_fun_eq_pi_map (fun i => (hm i).aemeasurable),
    Measure.map_map (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)) (Measurable.of_eval hm)]
  rfl

end StablePAM
