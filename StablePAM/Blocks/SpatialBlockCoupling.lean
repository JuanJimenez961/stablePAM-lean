import StablePAM.Blocks.SpatialBlockReduction

/-! An explicit common-uniform coupling for the independent-block reduction. The second
marginal is the sum law of independent copies of the true block masses. The coupling
is specified through real quantiles. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace StablePAM
open SectionFour WindowFubini

/-- The monotone real quantile coupling attains the coupling infimum. -/
theorem integral_abs_quantile_sub_eq_wassersteinOne {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    (∫ u, |realQuantile μ u-realQuantile ν u| ∂quantileUniform) = (wassersteinOne μ ν).toReal := by
  let f := quantilePotential μ ν
  have hf := quantilePotential_lipschitz μ ν
  have hi (m : Measure ℝ) [IsProbabilityMeasure m] (h : Integrable (fun x : ℝ => x) m) :
      Integrable (fun u => f (realQuantile m u)) quantileUniform := by
    apply (integrable_map_measure hf.continuous.aestronglyMeasurable (measurable_realQuantile m).aemeasurable).mp
    rw [map_realQuantile]; exact integrable_lipschitz_one h hf
  have he : (∫ u, f (realQuantile μ u)-f (realQuantile ν u) ∂quantileUniform)=
      ∫ u, |realQuantile μ u-realQuantile ν u| ∂quantileUniform :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => quantilePotential_quantile_gap μ ν hu)
  rw [integral_sub (hi μ hμ) (hi ν hν),← integral_map (measurable_realQuantile μ).aemeasurable hf.continuous.aestronglyMeasurable,
    ← integral_map (measurable_realQuantile ν).aemeasurable hf.continuous.aestronglyMeasurable,map_realQuantile,map_realQuantile] at he
  rw [wassersteinOne_eq_quantilePotential hμ hν,ENNReal.toReal_ofReal (abs_nonneg _)]
  change _ = |(∫ x, f x ∂μ)-∫ x, f x ∂ν|
  rw [he,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]

private lemma integrable_independentBlockSumLaw_id {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) P) :
    Integrable (fun x : ℝ => x) (independentBlockSumLaw P X) := by
  let M i := P.map (X i)
  have he (i : ι) : Integrable (fun v : ι → ℝ => v i) (Measure.pi M) := by
    apply (measurePreserving_eval M i).integrable_comp_of_integrable (g := fun x : ℝ => x)
    exact (integrable_map_measure aestronglyMeasurable_id (hm i).aemeasurable).mpr (hi i)
  unfold independentBlockSumLaw
  apply (integrable_map_measure aestronglyMeasurable_id (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)).aemeasurable).mpr
  exact integrable_finsetSum _ (fun i _ => he i)

/-- The full average and the sum law of independent true block masses are realized on
one uniform probability space at all radii, with the mean absolute discrepancy tending
to zero. This theorem uses quantile copies of both real observables. -/
theorem exists_L1_spatialIndependentSum_coupling {ι : Type*} {l : Filter ι} {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α q φ t B : ℝ} {β R : ι → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hq : 1<q) (hqa : q<α) (hφ : (d:ℝ)*(1-q/α)<φ) (hφ1 : φ≤1)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ i in l, 0<β i ∧ β i≤B)
    (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i)) :
    ∃ U V : ι → ℝ → ℝ, (∀ i, Measurable (U i) ∧ Measurable (V i)) ∧
      (∀ i, quantileUniform.map (U i) = fullWindowLaw N P α (β i) (R i) t) ∧
      (∀ i, quantileUniform.map (V i) = spatialIndependentSumLaw N P α (β i) t (R i) ((R i)^φ) (spatialBlockRadius d t (R i))) ∧
      Tendsto (fun i => ∫ u, |U i u-V i u| ∂quantileUniform) l (𝓝 0) := by
  let μ i := fullWindowLaw N P α (β i) (R i) t
  let ν i := spatialIndependentSumLaw N P α (β i) t (R i) ((R i)^φ) (spatialBlockRadius d t (R i))
  refine ⟨fun i => realQuantile (μ i),fun i => realQuantile (ν i),fun _ => ⟨measurable_realQuantile _,measurable_realQuantile _⟩,
    fun i => map_realQuantile (μ i),fun i => map_realQuantile (ν i),?_⟩
  have H := tendsto_wassersteinOne_spatialIndependentSumLaw hN hdim ha ha2 hd ht hq hqa hφ hφ1 hR hβ hbudget
  apply (show Tendsto (fun i => (wassersteinOne (μ i) (ν i)).toReal) l (𝓝 0) by
    simpa only [μ,ν,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H).congr'
  filter_upwards [hβ] with i hb
  symm
  apply integral_abs_quantile_sub_eq_wassersteinOne (integrable_fullWindowLaw_id hN ha ha2 hd hb.1.le ht.le)
  let b := (R i)^φ
  let L := spatialBlockRadius d t (R i)
  apply integrable_independentBlockSumLaw_id (X := fun j : ↥(spatialBlockIndices d (R i) b) => spatialBlockMass N α (β i) t (R i) b L j.val)
    (fun j => measurable_spatialBlockMass (N := N) (α := α) (β := β i) (t := t) (R := R i) (b := b) (L := L) j.val)
  intro j
  let E := spatialBlockWindow d (R i) ∩ spatialBlockCore b L j.val
  have H := spatial_field_integrable hN ha ha2 hd hb.1.le ht.le (R i)
  have H' : Integrable (fun v : (Fin d → ℝ) × Ω => ((R i)^(-(d:ℝ)/α)/β i)*(uStar α (β i) (N v.2) (t,v.1)-1))
      ((boxMeasure d (R i)).prod P) := (H.sub (integrable_const _)).const_mul _
  exact (H'.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (show E⊆spatialBlockWindow d (R i) from inter_subset_left)) le_rfl)).integral_prod_right
end StablePAM
