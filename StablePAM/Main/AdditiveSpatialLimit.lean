import StablePAM.Windows.AdditiveHeat
import StablePAM.Comparison.WassersteinWeak
import StablePAM.Comparison.ComparisonLawTransfer

/-! The introductory weak limit for the additive mild solution. -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace StablePAM.SectionFour.Additive
open WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t : ℝ}

/-- The introductory display for any jointly measurable version of the additive
field at the observation time. The limit is the noise of the unit cube on (0,t). -/
theorem spatial_limit (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (ha : 1 < α) (ha2 : α < 2) (hdα : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 < β) (ht : 0 < t)
    {v : (Fin d → ℝ) → Ω → ℝ} (hm : Measurable (uncurry v))
    (hv : ∀ x, IsDetStableIntegral N P α (fun q => β * pointHeat t x q) (v x)) :
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P α (rawCubeAmplitude d 1 t) Z ∧
      TendstoInDistribution (fun R ω => (β * R^((d:ℝ)/α))⁻¹ *
        ∫ x in Icc (fun _ => -R) (fun _ => R), v x ω) atTop Z (fun _ => P) P := by
  let X := fun (R : ℝ) ω => (β * R^((d:ℝ)/α))⁻¹ * ∫ x, v x ω ∂boxMeasure d R
  have mX (R : ℝ) : Measurable (X R) :=
    measurable_const.mul hm.stronglyMeasurable.integral_prod_left.measurable
  have hX (R : ℝ) (hR : 0 < R) := spatial_fubini hN ha ha2 hdα ht.le hβ hm hv hR
  let μ := standardStableLaw α ha ha2
  have hl := isStandardStableLaw_standardStableLaw ha ha2
  obtain ⟨_, Z, _, hZ, _, _⟩ := exists_window_stable_integrals hl hN ha ha2
    (R := (1 : ℝ)) zero_lt_one ht
  refine ⟨Z, ?_, fun R => (mX R).aemeasurable, hZ.measurable.aemeasurable, ?_⟩
  · simpa only [sharpStableAmplitude_eq_const_mul_rawCube, Real.one_rpow, one_mul] using hZ
  apply tendsto_probabilityMeasure_of_wassersteinOne
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (integrable_map_measure aestronglyMeasurable_id (mX R).aemeasurable).mpr (hX R hR).integrable
  · exact (integrable_map_measure aestronglyMeasurable_id hZ.measurable.aemeasurable).mpr hZ.integrable
  · let C := stableBoundaryCost d α t μ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun R : ℝ => ENNReal.ofReal (C * R⁻¹)) atTop (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.const_mul C))
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    apply (stable_integrals_boundary hl hN hd ha ha2 hR ht zero_lt_one (hX R hR) hZ).2.trans_eq
    congr 1
    dsimp [C, stableBoundaryCost, μ]
    ring

/-- Existence and convergence together, starting only from the model assumptions. -/
theorem exists_spatial_limit (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (ha : 1 < α) (ha2 : α < 2) (hdα : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 < β) (ht : 0 < t) :
    ∃ (v : (Fin d → ℝ) → Ω → ℝ) (Z : Ω → ℝ), Measurable (uncurry v) ∧
      (∀ x, IsDetStableIntegral N P α (fun q => β * pointHeat t x q) (v x)) ∧
      IsDetStableIntegral N P α (rawCubeAmplitude d 1 t) Z ∧
      TendstoInDistribution (fun R ω => (β * R^((d:ℝ)/α))⁻¹ *
        ∫ x in Icc (fun _ => -R) (fun _ => R), v x ω) atTop Z (fun _ => P) P := by
  obtain ⟨v,hm,hv,_,_⟩ := exists_additive_field hN ha ha2 hdα ht.le hβ
  obtain ⟨Z,hZ,hlim⟩ := spatial_limit hN hd ha ha2 hdα hβ ht hm hv
  exact ⟨v,Z,hm,hv,hZ,hlim⟩

end StablePAM.SectionFour.Additive
