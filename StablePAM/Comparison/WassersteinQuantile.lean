import StablePAM.Comparison.WassersteinOne
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Quantile coupling of two real probability measures and its optimal Lipschitz test. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace StablePAM

/-- A version of the generalized inverse CDF, defined on all of ℝ. -/
noncomputable def realQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

theorem realQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) (x : ℝ) :
    realQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  let S := {z : ℝ | u ≤ cdf μ z}
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨v,hv⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)).exists
  have hbdd : BddBelow S := ⟨b,fun z hz => le_of_not_gt fun hz' =>
    (not_le.mpr hb) (hz.trans (monotone_cdf μ hz'.le))⟩
  change (if u ∈ Ioo 0 1 then sInf S else 0) ≤ x ↔ _
  rw [ite_eq_left hu]
  refine ⟨?_,fun h => csInf_le hbdd h⟩
  intro h
  by_contra! hx
  have hright := ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
  have hnear : ∀ᶠ w in 𝓝[>] x, x < w := self_mem_nhdsWithin
  obtain ⟨w,hw,hf⟩ := (hnear.and (hright.eventually (gt_mem_nhds hx))).exists
  have hwlo : w ≤ sInf S := le_csInf ⟨v,hv.le⟩ fun z hz => le_of_not_gt fun hz' =>
    (not_le.mpr hf) (hz.trans (monotone_cdf μ hz'.le))
  exact (not_le.mpr hw) (hwlo.trans h)

theorem measurable_realQuantile (μ : Measure ℝ) : Measurable (realQuantile μ) := by
  apply measurable_of_Iic; intro x
  by_cases hx : 0 ≤ x
  · have he : realQuantile μ ⁻¹' Iic x = (Ioo (0:ℝ) 1)ᶜ ∪ (Ioo 0 1 ∩ Iic (cdf μ x)) := by
      ext u
      by_cases hu : u ∈ Ioo (0:ℝ) 1
      · simp only [mem_preimage,mem_Iic,mem_union,mem_compl_iff,mem_inter_iff,hu,not_true_eq_false,false_or,true_and,
          realQuantile_le_iff μ hu]
      · simp only [mem_preimage,mem_Iic,realQuantile,ite_false,mem_union,mem_compl_iff,hu,not_false_eq_true,
          true_or,hx]
    rw [he]; exact measurableSet_Ioo.compl.union (measurableSet_Ioo.inter measurableSet_Iic)
  · have he : realQuantile μ ⁻¹' Iic x = Ioo 0 1 ∩ Iic (cdf μ x) := by
      ext u
      by_cases hu : u ∈ Ioo (0:ℝ) 1
      · simp only [mem_preimage,mem_Iic,mem_inter_iff,hu,true_and,realQuantile_le_iff μ hu]
      · simp only [mem_preimage,mem_Iic,realQuantile,ite_false,mem_inter_iff,hu,false_and,hx]
    rw [he]; exact measurableSet_Ioo.inter measurableSet_Iic

noncomputable def quantileUniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure quantileUniform := ⟨by simp [quantileUniform,Real.volume_Ioo]⟩

theorem map_realQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    quantileUniform.map (realQuantile μ) = μ := by
  apply Measure.ext_of_Iic; intro x
  rw [Measure.map_apply (measurable_realQuantile μ) measurableSet_Iic,quantileUniform,
    Measure.restrict_apply ((measurable_realQuantile μ) measurableSet_Iic),← ofReal_cdf μ x]
  have e : realQuantile μ ⁻¹' Iic x ∩ Ioo 0 1 =ᵐ[(volume : Measure ℝ)] Ioc 0 (cdf μ x) := by
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ 1 from ae_iff.mpr (by simp)] with u hu
    change (realQuantile μ u ≤ x ∧ (0 < u ∧ u < 1)) ↔ (0 < u ∧ u ≤ cdf μ x)
    constructor
    · rintro ⟨H,hU⟩; exact ⟨hU.1,(realQuantile_le_iff μ hU x).mp H⟩
    · rintro ⟨h₁,h₂⟩
      have hU : u ∈ Ioo (0:ℝ) 1 := ⟨h₁,lt_of_le_of_ne (h₂.trans (cdf_le_one μ x)) hu⟩
      exact ⟨(realQuantile_le_iff μ hU x).mpr h₂,hU⟩
  rw [measure_congr e,Real.volume_Ioc,sub_zero]

/-- A unit-slope test that attains the transport cost of the joint quantile law. -/
noncomputable def quantileSlope (μ ν : Measure ℝ) (x : ℝ) : ℝ := if cdf μ x ≤ cdf ν x then 1 else -1

noncomputable def quantilePotential (μ ν : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, quantileSlope μ ν t

private theorem measurable_quantileSlope (μ ν : Measure ℝ) : Measurable (quantileSlope μ ν) :=
  Measurable.ite (measurableSet_le (monotone_cdf μ).measurable (monotone_cdf ν).measurable)
    measurable_const measurable_const

private theorem quantileSlope_norm (μ ν : Measure ℝ) (x : ℝ) : ‖quantileSlope μ ν x‖ = 1 := by
  unfold quantileSlope; split_ifs <;> simp

private theorem intervalIntegrable_quantileSlope (μ ν : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (quantileSlope μ ν) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1:ℝ)) (measure_Ioc_lt_top.ne)).mono'
    (measurable_quantileSlope μ ν).aestronglyMeasurable (ae_of_all _ fun x => (quantileSlope_norm μ ν x).le)

theorem quantilePotential_lipschitz (μ ν : Measure ℝ) : LipschitzWith 1 (quantilePotential μ ν) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,quantilePotential,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_quantileSlope μ ν 0 x) (intervalIntegrable_quantileSlope μ ν 0 y)]
  simpa only [Real.norm_eq_abs,one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := y) (b := x) (fun t _ => (quantileSlope_norm μ ν t).le)

theorem quantilePotential_quantile_gap (μ ν : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    quantilePotential μ ν (realQuantile μ u) - quantilePotential μ ν (realQuantile ν u) =
      |realQuantile μ u-realQuantile ν u| := by
  let x := realQuantile μ u
  let y := realQuantile ν u
  have e : quantilePotential μ ν x - quantilePotential μ ν y = ∫ t in y..x, quantileSlope μ ν t :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_quantileSlope μ ν 0 x)
      (intervalIntegrable_quantileSlope μ ν 0 y)
  change _ - _ = |x-y|
  rw [e]
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hsign (t : ℝ) (hy : y ≤ t) (hx : t < x) : quantileSlope μ ν t = 1 := by
      have h₁ := (realQuantile_le_iff ν hu t).mp hy
      have h₂ : cdf μ t < u := lt_of_not_ge (fun h => (not_le.mpr hx) ((realQuantile_le_iff μ hu t).mpr h))
      exact ite_eq_left (h₂.trans_le h₁).le
    calc _ = ∫ _t in y..x, (1:ℝ) := by
           apply intervalIntegral.integral_congr_ae
           filter_upwards [show ∀ᵐ z : ℝ, z ≠ x from ae_iff.mpr (by simp)] with z hz hz'
           rw [uIoc_of_le hxy] at hz'
           exact hsign z hz'.1.le (lt_of_le_of_ne hz'.2 hz)
         _ = _ := by simp
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),intervalIntegral.integral_symm]
    have hsign (t : ℝ) (hx : x ≤ t) (hy : t < y) : quantileSlope μ ν t = -1 := by
      have h₁ := (realQuantile_le_iff μ hu t).mp hx
      have h₂ : cdf ν t < u := lt_of_not_ge (fun h => (not_le.mpr hy) ((realQuantile_le_iff ν hu t).mpr h))
      exact ite_eq_right (not_le.mpr (h₂.trans_le h₁))
    have he : (∫ z in x..y, quantileSlope μ ν z) = ∫ _z in x..y, (-1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [show ∀ᵐ z : ℝ, z ≠ y from ae_iff.mpr (by simp)] with z hz hz'
      rw [uIoc_of_le hxy] at hz'
      exact hsign z hz'.1.le (lt_of_le_of_ne hz'.2 hz)
    rw [he]; simp

/-- Finite first moment makes every unit-Lipschitz observable integrable. -/
theorem integrable_lipschitz_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) : Integrable f μ := by
  apply ((integrable_const (|f 0|) (μ := μ)).add hμ.abs).mono' hf.continuous.aestronglyMeasurable
  apply ae_of_all; intro x
  have h := hf.dist_le_mul x 0
  simp only [Real.dist_eq,sub_zero,NNReal.coe_one,one_mul] at h
  change |f x| ≤ |f 0|+|x|
  have h' := abs_add_le (f x-f 0) (f 0)
  rw [sub_add_cancel] at h'
  linarith

/-- On ℝ the infimal coupling cost equals the gap of the explicit 1-Lipschitz quantile potential. -/
theorem wassersteinOne_eq_quantilePotential {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    wassersteinOne μ ν = ENNReal.ofReal |(∫ x, quantilePotential μ ν x ∂μ) -
      ∫ y, quantilePotential μ ν y ∂ν| := by
  let f := quantilePotential μ ν
  let X := realQuantile μ
  let Y := realQuantile ν
  have hf : LipschitzWith 1 f := quantilePotential_lipschitz μ ν
  have hi := integrable_lipschitz_one hμ hf
  have hj := integrable_lipschitz_one hν hf
  apply le_antisymm _ (lipschitz_integral_le_wassersteinOne hf hi hj)
  have hmX : quantileUniform.map X = μ := map_realQuantile μ
  have hmY : quantileUniform.map Y = ν := map_realQuantile ν
  have hX : Measurable X := measurable_realQuantile μ
  have hY : Measurable Y := measurable_realQuantile ν
  have hfi : Integrable (fun u => f (X u)) quantileUniform := by
    apply (integrable_map_measure hf.continuous.aestronglyMeasurable hX.aemeasurable).mp
    rwa [hmX]
  have hfj : Integrable (fun u => f (Y u)) quantileUniform := by
    apply (integrable_map_measure hf.continuous.aestronglyMeasurable hY.aemeasurable).mp
    rwa [hmY]
  have he : ∀ᵐ u ∂quantileUniform, f (X u)-f (Y u) = |X u-Y u| :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun u hu => quantilePotential_quantile_gap μ ν hu)
  have hnonneg := he.mono fun u e => (abs_nonneg _).trans_eq e.symm
  have h₂ : (∫ u, f (X u) - f (Y u) ∂quantileUniform) = (∫ x, f x ∂μ) - ∫ y, f y ∂ν := by
    rw [integral_sub hfi hfj,← integral_map hX.aemeasurable hf.continuous.aestronglyMeasurable,
      ← integral_map hY.aemeasurable hf.continuous.aestronglyMeasurable,hmX,hmY]
  calc
    wassersteinOne μ ν = wassersteinOne (quantileUniform.map X) (quantileUniform.map Y) :=
      congrArg₂ wassersteinOne hmX.symm hmY.symm
    _ ≤ ∫⁻ u, ENNReal.ofReal |X u-Y u| ∂quantileUniform := wassersteinOne_map_le _ hX hY
    _ = ENNReal.ofReal (∫ u, f (X u)-f (Y u) ∂quantileUniform) := by
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun u => f (X u)-f (Y u)) (hfi.sub hfj) hnonneg]
      exact lintegral_congr_ae (he.mono (fun _ e => congrArg ENNReal.ofReal e.symm))
    _ ≤ _ := by rw [h₂]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Kantorovich–Rubinstein upper direction, with the manuscript's coupling definition. -/
theorem wassersteinOne_le_of_lipschitz {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) {C : ℝ}
    (hbound : ∀ f : ℝ → ℝ, LipschitzWith 1 f → |(∫ x, f x ∂μ) - ∫ y, f y ∂ν| ≤ C) :
    wassersteinOne μ ν ≤ ENNReal.ofReal C := by
  rw [wassersteinOne_eq_quantilePotential hμ hν]
  exact ENNReal.ofReal_le_ofReal (hbound _ (quantilePotential_lipschitz μ ν))

end StablePAM
