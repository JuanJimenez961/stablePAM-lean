import StablePAM.Blocks.SpatialBlockTails
import StablePAM.Main.WindowWeakConvergence

/-! Reduces failure of weak convergence of the full solution to divergence of the
one-dimensional tails of the true block masses. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace StablePAM
open SectionFour

/-- If the block tails diverge at each positive threshold, the normalized full PAM
law cannot converge to any probability law along this sequence. -/
theorem not_tendsto_fullWindowLaw_of_spatialBlockTails
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α q φ t B : ℝ} {R β : ℕ → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hq : 1<q) (hqa : q<α)
    (hφ : (d:ℝ)*(1-q/α)<φ) (hφ' : φ<1/α) (hR : Tendsto R atTop atTop)
    (hβ : ∀ᶠ i in atTop, 0<β i ∧ β i≤B)
    (hbudget : ∀ᶠ i in atTop, 1≤comparisonRate α (β i) (R i))
    (hdiv : ∀ z>0, Tendsto (fun n => ∑ i ∈ spatialBlockIndices d (R n) ((R n)^φ),
      P.real {ω | z < spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) i ω}) atTop atTop)
    (ρ : ProbabilityMeasure ℝ) :
    ¬ Tendsto (fun n => fullWindowProbabilityLaw N P α (β n) (R n) t) atTop (𝓝 ρ) := by
  classical
  intro hconv
  let W n := spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n))
  let s n := spatialBlockIndices d (R n) ((R n)^φ)
  let ν (n : ℕ) : ProbabilityMeasure ℝ := ⟨spatialIndependentSumLaw N P α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)), inferInstance⟩
  have hφ1 := hφ'.le.trans ((div_le_one (zero_lt_one.trans ha)).mpr ha.le)
  have hdist := tendsto_wassersteinOne_spatialIndependentSumLaw hN hdim ha ha2 hd ht hq hqa hφ hφ1 hR hβ hbudget
  have hw : Tendsto ν atTop (𝓝 ρ) := tendsto_probabilityMeasure_of_wassersteinOne_close hconv hdist
  have tight : IsTightMeasureSet (range (fun n => (ν n : Measure ℝ))) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hw)
  obtain ⟨δ,hδ,hcf⟩ := charFun_norm_lower_of_tight tight
  let r := 2/δ
  have hr : 0<r := by dsimp [r]; positivity
  have hnull := spatialBlockMass_infinitesimal hN hdim ha ha2 hd ht hφ' hR (hβ.mono fun _ h => h.1) hbudget hr (by norm_num : (0:ℝ)<1/2)
  obtain ⟨n,hn,hg⟩ := (hnull.and ((hdiv (2*r) (by positivity)).eventually_gt_atTop (4*Real.log 4))).exists
  let μ i := P.map (W n i)
  have hm (i) : Measurable (W n i) := measurable_spatialBlockMass (N := N) (α := α) (β := β n) (R := R n) (t := t) (L := spatialBlockRadius d t (R n)) (b := (R n)^φ) i
  have hcen (i) (_hi : i∈s n) : 1/2≤(μ i).real {x | |x|≤r} := by
    rw [show {x : ℝ | |x|≤r}={x | r < |x|}ᶜ by ext; simp,measureReal_compl (measurableSet_lt measurable_const continuous_abs.measurable),probReal_univ]
    rw [show μ i = P.map (W n i) by rfl,map_measureReal_apply (hm i) (measurableSet_lt measurable_const continuous_abs.measurable)]
    change 1/2≤1-P.real {ω | r < |W n i ω|}
    have H : P.real {ω | r < |W n i ω|} ≤ 1/2 := hn i
    linarith
  have hp (u : ℝ) (hu : |u|≤2*r⁻¹) : 1/2≤‖∏ i∈s n,charFun (μ i) u‖ := by
    apply (hcf n u (hu.trans_eq (by dsimp [r]; field_simp))).trans_eq
    congr 1
    have H := congrFun (charFun_spatialIndependentSumLaw (N := N) (P := P) (α := α) (β := β n) (R := R n) (t := t)
      (L := spatialBlockRadius d t (R n)) (b := (R n)^φ)) u
    apply H.trans
    rw [Finset.prod_apply,Finset.prod_subtype (s n) (fun i => Iff.rfl) (fun i => charFun (μ i) u)]
  have H := independent_row_tail_sum_le (s n) μ hr hcen hp
  have He (i) : (μ i).real (Ioi (2*r)) = P.real {ω | 2*r<W n i ω} := map_measureReal_apply (hm i) measurableSet_Ioi
  simp_rw [He] at H
  exact (not_lt_of_ge H) hg

end StablePAM
