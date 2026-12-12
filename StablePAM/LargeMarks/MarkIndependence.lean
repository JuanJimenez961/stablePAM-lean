import PoissonRM.IndependentSplit
import StablePAM.Moments.GeneralMoment

/-! Disjoint restrictions of any noise satisfying the Mecke hypothesis can
be integrated on independent copies of the original sample space. -/
open MeasureTheory ProbabilityTheory Set ENNReal
namespace StablePAM
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (Atom X)} [SigmaFinite μ]

/-- The joint law of disjoint restrictions of a Poisson configuration. -/
theorem map_pair_restrict_eq_independent (hN : SatisfiesMecke N P μ)
    {A B : Set (Atom X)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    P.map (fun ω => ((N ω).restrict A,(N ω).restrict B)) =
      (P.prod P).map (fun v : Ω × Ω => ((N v.1).restrict A,(N v.2).restrict B)) := by
  let M := (N.restrict hA).comap Prod.fst (measurable_fst (β := Ω)) +
    (N.restrict hB).comap Prod.snd (measurable_snd (α := Ω))
  have hS : SatisfiesMecke M (P.prod P) (μ.restrict (A ∪ B)) := by
    rw [Measure.restrict_union hd hB]
    exact satisfiesMecke_independent_add (satisfiesMecke_restrict hN hA) (satisfiesMecke_restrict hN hB)
  let Φ := fun m : Measure (Atom X) => (m.restrict A,m.restrict B)
  have hΦ : Measurable Φ := (measurable_restrict_measure hA).prodMk (measurable_restrict_measure hB)
  have h := map_comp_eq_of_satisfiesMecke (satisfiesMecke_restrict hN (hA.union hB)) hS hΦ
  have e1 (ω : Ω) : Φ ((N.restrict (hA.union hB)) ω) = ((N ω).restrict A,(N ω).restrict B) := by
    simp only [Φ,Kernel.restrict_apply,Measure.restrict_restrict_of_subset subset_union_left,
      Measure.restrict_restrict_of_subset subset_union_right]
  have e2 (v : Ω × Ω) : Φ (M v) = ((N v.1).restrict A,(N v.2).restrict B) := by
    simp only [Φ,M,add_apply,Kernel.comap_apply,Kernel.restrict_apply,Measure.restrict_add,
      Measure.restrict_restrict hA,Measure.restrict_restrict hB,inter_self,hd.inter_eq,hd.symm.inter_eq,
      Measure.restrict_empty,add_zero,zero_add]
  simpa only [e1,e2] using h

theorem lintegral_pair_restrict (hN : SatisfiesMecke N P μ)
    {A B : Set (Atom X)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    {f : Measure (Atom X) × Measure (Atom X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ((N ω).restrict A,(N ω).restrict B) ∂P =
      ∫⁻ v, ∫⁻ u, f ((N v).restrict A,(N u).restrict B) ∂P ∂P := by
  have h1 := (measurable_restrict_measure hA).comp N.measurable
  have h2 := (measurable_restrict_measure hB).comp N.measurable
  have h3 : Measurable (fun v : Ω × Ω => ((N v.1).restrict A,(N v.2).restrict B)) :=
    (h1.comp measurable_fst).prodMk (h2.comp measurable_snd)
  calc
    _ = ∫⁻ z, f z ∂P.map (fun ω => ((N ω).restrict A,(N ω).restrict B)) :=
      (lintegral_map hf (h1.prodMk h2)).symm
    _ = _ := by
      rw [map_pair_restrict_eq_independent hN hA hB hd,lintegral_map hf h3]
      exact lintegral_prod _ (hf.comp h3).aemeasurable

/-- Transfer for raw configuration functionals measurable on finitized inputs.
This includes iterated integrals, whose joint measurability uses s-finite kernels. -/
theorem lintegral_pair_restrict_finitize (hN : SatisfiesMecke N P μ)
    {A B : Set (Atom X)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (f : Measure (Atom X) → Measure (Atom X) → ℝ≥0∞)
    (hf : Measurable (fun v : Measure (Atom X) × Measure (Atom X) =>
      f (finitize (μ.restrict A) v.1) (finitize (μ.restrict B) v.2))) :
    ∫⁻ ω, f ((N ω).restrict A) ((N ω).restrict B) ∂P =
      ∫⁻ v, ∫⁻ u, f ((N v).restrict A) ((N u).restrict B) ∂P ∂P := by
  have eA := ae_finitize_eq (satisfiesMecke_restrict hN hA)
  have eB := ae_finitize_eq (satisfiesMecke_restrict hN hB)
  simp only [Kernel.restrict_apply] at eA eB
  apply Eq.trans _ ((lintegral_pair_restrict hN hA hB hd hf).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [eA,eB] with ω ea eb
    simp only [ea,eb]
  · apply lintegral_congr_ae
    filter_upwards [eA] with v ea
    apply lintegral_congr_ae
    filter_upwards [eB] with u eb
    simp only [ea,eb]

end StablePAM
