import StablePAM.Blocks.PairDyadicProbability
import StablePAM.Comparison.ComparisonRateScales

/-! Nondegenerate parameters for the unbounded-budget case and the pair-coefficient estimate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM

/-- Unit coupling is uniformly bounded and gives divergent budget along all real radii. -/
theorem unit_coupling_unbounded_rate (α : ℝ) :
    Tendsto (fun R : ℝ => SectionFour.comparisonRate α 1 R) atTop atTop := by
  simpa [SectionFour.comparisonRate] using Real.tendsto_log_atTop

attribute [local irreducible] pairLimitCoefficient cutoffSol heat

/-- The coefficient is strictly positive with positive probability whenever the observation window
has positive volume and both heat times are positive. -/
theorem pairLimitCoefficient_pos_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β t p : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (hβ : 0≤β)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (B : Set (Fin d → ℝ)) (hB : 0<volume B)
    (e v : Atom (Fin d → ℝ)) (he : 0≤e.1) (hev : e.1<v.1) (hv : v.1<t) :
    0 < P.real {ω | 0 < pairLimitCoefficient α β t (pairDyadicCutoff α p) (volume.restrict B) (N ω) e v} := by
  have hk : 0 < pairProbabilityK d α p β t := by dsimp [pairProbabilityK]; positivity
  have h := pairLimitCoefficient_probability hN ha hβ (le_refl β) hp hp2 hd B e v he hev.le hv
  have hg : 0 < (heat (v.1-e.1) v.2.1 e.2.1).toReal :=
    ENNReal.toReal_pos (heat_ne_zero (sub_pos.mpr hev) _ _) (heat_ne_top _ _ _)
  have hm : Measurable fun x : Fin d → ℝ => heat (t-v.1) x v.2.1 :=
    measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hpos : 0 < (∫⁻ x in B, heat (t-v.1) x v.2.1) := by
    rw [setLIntegral_pos_iff hm]
    have hfull : Function.support (fun x : Fin d → ℝ => heat (t-v.1) x v.2.1) = univ :=
      eq_univ_of_forall fun x => heat_ne_zero (sub_pos.mpr hv) _ _
    rw [hfull,univ_inter]
    exact hB
  have hfin : (∫⁻ x in B,heat (t-v.1) x v.2.1) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    apply (setLIntegral_le_lintegral _ _).trans_eq
    simpa only [heat_comm (t-v.1) _ v.2.1] using heat_lintegral_eq_one (sub_pos.mpr hv) v.2.1
  have hprof := ENNReal.toReal_pos hpos.ne' hfin
  have hth : 0 < Real.exp (-(α*β*t/(α-1))) * (heat (v.1-e.1) v.2.1 e.2.1).toReal *
      (∫⁻ x in B, heat (t-v.1) x v.2.1).toReal / 8 := div_pos (mul_pos (mul_pos (Real.exp_pos _) hg) hprof) (by norm_num)
  exact ((Real.rpow_pos_of_pos (mul_pos (by norm_num : 0<(2:ℝ)) hk) _).trans_le h).trans_le
    (measureReal_mono fun ω hω => hth.trans_le hω)

end StablePAM
