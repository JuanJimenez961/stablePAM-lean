import StablePAM.Corollaries.RectangleConvergence
import StablePAM.Moments.SpatialCutoffMoment

/-! The finite-dimensional distribution limit in Corollary 1.3 on the actual noise. -/
open MeasureTheory ProbabilityTheory Set Filter Function Real
open scoped Topology ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α : ℝ}

/-- All finite collections of rectangular windows converge jointly in distribution, including
overlaps and zero observation times. The limit uses one Poisson random measure for the entire family. -/
theorem rectangle_finite_dimensional_convergence {J ι : Type*} [Fintype J] {L : Filter ι} [L.IsCountablyGenerated]
    (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d) (ha : 1 < α) (ha2 : α < 2)
    (hda : (d:ℝ)*(α-1)/2 < 1) (l u : J → Fin d → ℝ) (hl : ∀ j,l j ≤ u j)
    (t : J → ℝ) (ht : ∀ j,0 ≤ t j) {r c : ι → ℝ} (hR : Tendsto r L atTop)
    (hc : ∀ᶠ i in L, 0 < c i) (hcrit : Tendsto (fun i => (c i)^α*Real.log (r i)) L (𝓝 0)) {Z : Ω → J → ℝ}
    (hZ : ∀ j, IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α 1 (t j)) (fun ω => Z ω j)) :
    TendstoInDistribution (fun i ω j => rectangleFullAverage (l j) (u j) α (c i) (r i) (t j) (N ω)) L Z (fun _ => P) P := by
  classical
  obtain ⟨γ,p,p',hγ,_,hp,hpp,hp'2,hgap,_⟩ := exists_spatial_moment_exponents ha ha2 hda
  have hpd : (d:ℝ)*(p-1)/2 < 1 := by linarith only [hgap,mul_nonneg hγ (sub_nonneg.mpr hp.le)]
  let U := fun (i : ι) (ω : Ω) j => rectangleFullAverage (l j) (u j) α (c i) (r i) (t j) (N ω)
  let r' := fun i => max 1 (r i)
  have hr' (i) : 0 < r' i := zero_lt_one.trans_le (le_max_left _ _)
  choose Y hY _ using fun i j => exists_rectangleSharpIntegral hN ha ha2 (l j) (u j) (hl j) (hr' i) (ht j)
  let X := fun i (ω : Ω) (j : J) => Y i j ω
  have hX (i) : Measurable (X i) := Measurable.of_eval fun j => (hY i j).measurable
  have hU (i) : Measurable (U i) := Measurable.of_eval fun j => measurable_rectangleFullAverage (l j) (u j)
  have hZm : Measurable Z := Measurable.of_eval fun j => (hZ j).measurable
  have hdistr : TendstoInDistribution X L Z (fun _ => P) P := by
    refine ⟨fun i => (hX i).aemeasurable,hZm.aemeasurable,?_⟩
    apply tendsto_const_nhds.congr' (.of_forall fun i => ?_)
    apply Subtype.ext
    exact (joint_rectangleSharp_law hN (zero_lt_one.trans ha) (hr' i) l u t (X := X i) (hY i) hZ).symm
  apply tendstoInDistribution_of_tendstoInMeasure_sub (X := X) U Z hdistr _ (fun i => (hU i).aemeasurable)
  apply tendstoInMeasure_finite_vector
  intro j
  have hv : ∀ᶠ i in L, IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α (r i) (t j)) (Y i j) := by
    filter_upwards [hR.eventually_ge_atTop 1] with i hr
    simpa only [r',max_eq_right hr] using hY i j
  have he := rectangle_mean_error_tendsto hN (l j) (u j) (hl j) hd ha hp (hpp.trans hp'2) hpd
    (ht j) hR hc hcrit hv
  let D := fun i ω => U i ω j - Y i j ω
  have hme (i) : Measurable (D i) := (measurable_rectangleFullAverage (l j) (u j)).sub (hY i j).measurable
  have hInt : ∀ᶠ i in L, Integrable (D i) P := hc.mono fun i hci =>
    (integrable_rectangleFullAverage (l j) (u j) hN ha ha2 hda hci.le (ht j)).sub (hY i j).integrable
  apply tendstoInMeasure_of_lintegral (fun i => (hme i).aestronglyMeasurable.sub aestronglyMeasurable_const)
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp he
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [hInt] with i hi
  change ENNReal.ofReal (∫ ω, |D i ω| ∂P) = ∫⁻ ω, ‖D i ω-0‖ₑ ∂P
  simpa only [sub_zero,Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hi

/-- An unconditional version with a jointly realized, componentwise sharp integral as limit. -/
theorem exists_rectangle_finite_dimensional_limit {J ι : Type*} [Fintype J] {L : Filter ι} [L.IsCountablyGenerated]
    (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d) (ha : 1 < α) (ha2 : α < 2)
    (hda : (d:ℝ)*(α-1)/2 < 1) (l u : J → Fin d → ℝ) (hl : ∀ j,l j ≤ u j)
    (t : J → ℝ) (ht : ∀ j,0 ≤ t j) {r c : ι → ℝ} (hR : Tendsto r L atTop)
    (hc : ∀ᶠ i in L, 0 < c i) (hcrit : Tendsto (fun i => (c i)^α*Real.log (r i)) L (𝓝 0)) :
    ∃ Z : Ω → J → ℝ, (∀ j, IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α 1 (t j)) (fun ω => Z ω j)) ∧
      TendstoInDistribution (fun i ω j => rectangleFullAverage (l j) (u j) α (c i) (r i) (t j) (N ω)) L Z (fun _ => P) P := by
  choose Z hZ _ using fun j => exists_rectangleSharpIntegral hN ha ha2 (l j) (u j) (hl j) zero_lt_one (ht j)
  exact ⟨fun ω j => Z j ω,hZ,rectangle_finite_dimensional_convergence hN hd ha ha2 hda l u hl t ht hR hc hcrit hZ⟩

end StablePAM.SectionFour
