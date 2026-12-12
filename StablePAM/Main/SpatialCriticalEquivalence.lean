import StablePAM.Blocks.SpatialQualifiedPairs
import StablePAM.Blocks.QualifiedPairCell

/-! The sharp criterion for weak convergence of the normalized spatial PAM averages. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace StablePAM.SectionFour

private lemma qualified_spatialPairCell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t B b L A σ : ℝ} {k c : Fin d → ℤ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1)
    (ht : 0<t) (hb : 0<β) (hbB : β≤B) (hw : 0<b) (hL : 0≤L)
    (hret : (3:ℝ)/4≤1-2*d*Real.exp (-(L^2)/(2*t))) (hc : c∈spatialUnitCells b L k) :
    SpatialQualifiedCell N P α β t A b L σ (pairCellThreshold d α B t) (pairCellSuccess d α (upperExponent d α) B t) k c := by
  obtain ⟨hp,hp2,hdp⟩ := upperExponent_spec (d := d) ha2 hd
  obtain ⟨G,hG,hsub,hprob,hforce⟩ := exists_qualified_pair_cell (A := A) (σ := σ)
    hN ha hb hbB ht hp hp2 hdp hw hL hret hc
  exact ⟨G,hG,hsub,hprob,hforce.mono fun _ h hg => (h hg).le⟩

/-- The true block tail probabilities have a divergent sum at every fixed positive
threshold along an unbounded-budget sequence, as in the many-large-blocks proposition. -/
theorem spatialBlock_tail_sum_tendsto_atTop
    {ι : Type*} {l : Filter ι} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t B φ : ℝ} {β R : ι → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hφ : 0<φ) (hφ' : φ<1/α)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : Tendsto (fun n => comparisonRate α (β n) (R n)) l atTop) (z : ℝ) :
    Tendsto (fun n => ∑ k∈spatialBlockIndices d (R n) ((R n)^φ),
      P.real {ω | z<spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) k ω}) l atTop := by
  apply tendsto_spatialBlockTails_of_qualifiedCells hN hdim ha ha2 hd ht (pairCellThreshold_pos d α B ht)
    (pairCellSuccess_pos d α (upperExponent d α) B t) hφ hφ' hR hβ hbudget z
  filter_upwards [hR.eventually_gt_atTop 0,hβ,hR.eventually (spatialPair_retained_eventually hdim ht)] with n hR' hb hret k _ c hc
  exact qualified_spatialPairCell hN ha ha2 hd ht hb.1 hb.2 (Real.rpow_pos_of_pos hR' _) (Real.sqrt_nonneg _) hret hc

/-- Along any sequence with divergent critical budget and bounded positive coupling,
the normalized full field cannot converge weakly to any probability law. -/
theorem not_tendsto_fullWindowLaw_of_unbounded_budget
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t B : ℝ} {β R : ℕ → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hR : Tendsto R atTop atTop)
    (hβ : ∀ᶠ n in atTop, 0<β n ∧ β n≤B)
    (hbudget : Tendsto (fun n => comparisonRate α (β n) (R n)) atTop atTop) (ρ : ProbabilityMeasure ℝ) :
    ¬Tendsto (fun n => fullWindowProbabilityLaw N P α (β n) (R n) t) atTop (𝓝 ρ) := by
  obtain ⟨q,φ,hq,_,hqa,hφ,hφ'⟩ := exists_spatialBlockExponents (α := α) hdim ha
  have hφ0 := (mul_pos (Nat.cast_pos.mpr hdim) (sub_pos.mpr ((div_lt_one (zero_lt_one.trans ha)).mpr hqa))).trans hφ
  exact not_tendsto_fullWindowLaw_of_spatialBlockTails hN hdim ha ha2 hd ht hq hqa hφ hφ' hR hβ
    (hbudget.eventually_ge_atTop 1) (fun z _ => spatialBlock_tail_sum_tendsto_atTop hN hdim ha ha2 hd ht hφ0 hφ' hR hβ hbudget z) ρ

/-- The main weak convergence equivalence. The coupling may vary with radius and may
exceed one, provided that it is positive and bounded for all sufficiently large radii. -/
theorem fullWindowLaw_weak_iff
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t B : ℝ} {β : ℝ → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hβ : ∀ᶠ R in atTop, 0<β R ∧ β R≤B) :
    Tendsto (fun R => fullWindowProbabilityLaw N P α (β R) R t) atTop
      (𝓝 (sharpBoxProbabilityLaw d α t (standardStableLaw α ha ha2))) ↔
    Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0) := by
  apply fullWindowLaw_weak_iff_of_qualifiedCells hN hdim ha ha2 hd ht hβ
    (pairCellThreshold_pos d α B ht) (pairCellSuccess_pos d α (upperExponent d α) B t)
  intro β' A b L σ k c hb hbB hw hL hret hc _ _ _
  exact qualified_spatialPairCell hN ha ha2 hd ht hb hbB hw hL hret hc

end StablePAM.SectionFour
