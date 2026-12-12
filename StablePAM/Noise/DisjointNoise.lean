import StablePAM.LargeMarks.MarkIndependence

/-! Joint independence of restrictions of an arbitrary Mecke noise, including
measurable sets with pairwise null intersections. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
namespace StablePAM
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {μ : Measure (Atom X)} [SigmaFinite μ]

theorem ae_count_null (hN : SatisfiesMecke N P μ) {A : Set (Atom X)} (hA : MeasurableSet A) (hz : μ A=0) :
    ∀ᵐ ω ∂P, N ω A = 0 := by
  have H := hN.mecke (fun p _ => A.indicator (fun _ => (1:ℝ≥0∞)) p)
    ((measurable_const.indicator hA).comp measurable_fst) ((measurable_const.indicator hA).comp measurable_fst)
  simp only [lintegral_indicator_const hA,one_mul,lintegral_const,measure_univ,mul_one,hz] at H
  exact (lintegral_eq_zero_iff' ((N.measurable_coe hA).aemeasurable)).mp H

theorem indepFun_restrict_noise (hN : SatisfiesMecke N P μ) {A B : Set (Atom X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : μ (A ∩ B) = 0) :
    IndepFun (fun ω => (N ω).restrict A) (fun ω => (N ω).restrict B) P := by
  let D := B \ A
  have hD : MeasurableSet D := hB.diff hA
  have hpair := map_pair_restrict_eq_independent hN hA hD disjoint_sdiff_right
  have mA := (measurable_restrict_measure hA).comp N.measurable
  have mD := (measurable_restrict_measure hD).comp N.measurable
  have hind : IndepFun (fun ω => (N ω).restrict A) (fun ω => (N ω).restrict D) P :=
    (indepFun_iff_map_prod_eq_prod_map_map mA.aemeasurable mD.aemeasurable).mpr
      (hpair.trans (Measure.map_prod_map P P mA mD).symm)
  apply hind.congr EventuallyEq.rfl
  filter_upwards [ae_count_null hN (hA.inter hB) hd] with ω hω
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ p ∂N ω, p ∉ A ∩ B from ae_iff.mpr (by simpa using hω)] with p hp
  exact ⟨fun h => h.1,fun h => ⟨h,fun a => hp ⟨a,h⟩⟩⟩

/-- Independence is mutual, and requires no bound on the intensity of each set. -/
theorem iIndepFun_restrict_noise {J : Type*} (hN : SatisfiesMecke N P μ) (A : J → Set (Atom X))
    (hm : ∀ j, MeasurableSet (A j)) (hd : ∀ i j, i≠j → μ (A i ∩ A j) = 0) :
    iIndepFun (fun j ω => (N ω).restrict (A j)) P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro sets hmS
    let B := ⋃ j ∈ s, A j
    have hB : MeasurableSet B := s.measurableSet_biUnion (fun j _ => hm j)
    have hdis : μ (A i ∩ B) = 0 := by
      apply measure_mono_null (t := ⋃ j ∈ s, A i ∩ A j)
      · intro p hp
        obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp hp.2
        exact mem_iUnion₂.mpr ⟨j,hj,hp.1,hp'⟩
      · exact (measure_biUnion_null_iff s.countable_toSet).mpr (fun j hj => hd i j (fun e => hi (e ▸ hj)))
    let T := ⋂ j ∈ s, (fun m : Measure (Atom X) => m.restrict (A j)) ⁻¹' sets j
    have hT : MeasurableSet T := s.measurableSet_biInter fun j hj => (measurable_restrict_measure (hm j)) (hmS j (Finset.mem_insert_of_mem hj))
    have eqT : (fun ω => (N ω).restrict B) ⁻¹' T = ⋂ j ∈ s, (fun ω => (N ω).restrict (A j)) ⁻¹' sets j := by
      ext ω
      simp only [T,mem_preimage,mem_iInter]
      constructor <;> intro H j hj <;> specialize H j hj
      all_goals simpa only [Measure.restrict_restrict_of_subset (show A j ⊆ B from subset_iUnion₂_of_subset j hj Subset.rfl)] using H
    have H := (indepFun_restrict_noise hN (hm i) hB hdis).measure_inter_preimage_eq_mul (sets i) T (hmS i (Finset.mem_insert_self ..)) hT
    rw [eqT,ih (fun j hj => hmS j (Finset.mem_insert_of_mem hj))] at H
    simpa only [Finset.set_biInter_insert,Finset.prod_insert hi] using H

end StablePAM
