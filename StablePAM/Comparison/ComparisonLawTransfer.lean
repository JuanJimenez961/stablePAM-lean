import StablePAM.Windows.WindowCutoffRemoval
import StablePAM.Comparison.ComparisonRateScales
import StablePAM.Comparison.WassersteinQuantile
import StablePAM.Comparison.WindowTransport
import StablePAM.Noise.StableSmoothing

/-! Transferring finite-cutoff test estimates to the laws in the Wasserstein theorem. -/
open MeasureTheory ProbabilityTheory Set ENNReal Function Filter
open scoped Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t : ℝ}

noncomputable def fullWindowLaw (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω) (α β R t : ℝ) : Measure ℝ :=
  P.map fun ω => fullWindowAverage α β R t (N ω)

noncomputable def sharpBoxLaw (d : ℕ) (α t : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.map (((stableNormalization α * (2:ℝ)^d*t)^(1/α)) * ·)

instance : IsProbabilityMeasure (fullWindowLaw N P α β R t) :=
  by unfold fullWindowLaw; infer_instance

instance {μ : Measure ℝ} [IsProbabilityMeasure μ] : IsProbabilityMeasure (sharpBoxLaw d α t μ) :=
  by unfold sharpBoxLaw; infer_instance

theorem integrable_fullWindowLaw_id (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    Integrable (fun x : ℝ => x) (fullWindowLaw N P α β R t) :=
  (integrable_map_measure aestronglyMeasurable_id measurable_fullWindowAverage.aemeasurable).mpr
    (integrable_fullWindowAverage hN hα hα2 hd hβ ht)

theorem integrable_sharpBoxLaw_id {μ : Measure ℝ} (hi : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x : ℝ => x) (sharpBoxLaw d α t μ) :=
  (integrable_map_measure aestronglyMeasurable_id (measurable_const.mul measurable_id).aemeasurable).mpr (hi.const_mul _)

theorem integral_fullWindowLaw {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂fullWindowLaw N P α β R t) = ∫ ω, f (fullWindowAverage α β R t (N ω)) ∂P :=
  integral_map measurable_fullWindowAverage.aemeasurable hf.aestronglyMeasurable

theorem lipschitz_integral_sub_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) :
    |(∫ ω, f (X ω) ∂P) - ∫ ω, f (Y ω) ∂P| ≤ ∫ ω, |X ω-Y ω| ∂P := by
  have hfX (Z : Ω → ℝ) (hZ : Integrable Z P) : Integrable (fun ω => f (Z ω)) P := by
    apply ((integrable_const (|f 0|) (μ := P)).add hZ.abs).mono' (hf.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    refine ae_of_all _ fun ω => ?_
    have h := hf.dist_le_mul (Z ω) 0
    simp only [Real.dist_eq,sub_zero,NNReal.coe_one,one_mul] at h
    change |f (Z ω)| ≤ |f 0|+|Z ω|
    have hv := abs_add_le (f (Z ω)-f 0) (f 0)
    rw [sub_add_cancel] at hv
    linarith
  rw [← integral_sub (hfX X hX) (hfX Y hY)]
  apply abs_integral_le_integral_abs.trans (integral_mono ((hfX X hX).sub (hfX Y hY)).abs (hX.sub hY).abs _)
  intro ω; change |f (X ω)-f (Y ω)| ≤ |X ω-Y ω|; simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.dist_le_mul (X ω) (Y ω)

theorem cutoff_expectation_removal (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 < β) (hR : 0 < R) (ht : 0 ≤ t) (ha : 0 < a)
    (hab : a ≤ b) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ x, f x ∂fullWindowLaw N P α β R t) - ∫ ω, f (compensatedM α β a b R t t (N ω)) ∂P| ≤
    windowSmallMarkError N P α β R t a + ((2:ℝ)^(d+1)*α*t/(α-1)) * (R^((d:ℝ)/α)/b)^(α-1) := by
  rw [integral_fullWindowLaw hf.continuous.measurable]
  have hi := (cutoffM_integrable (R := R) hN hα hβ.le ha hab ht le_rfl).congr
    ((cutoffM_eq_compensated hN hα hβ.le ha hab ht le_rfl).mono fun _ h => h.2.2)
  exact (lipschitz_integral_sub_le hf (integrable_fullWindowAverage hN hα hα2 hd hβ.le ht) hi).trans
    (fullWindowAverage_cutoff_error hN hα hα2 hd hβ hR ht ha hab)

noncomputable def stableBoundaryCost (d : ℕ) (α t : ℝ) (μ : Measure ℝ) : ℝ :=
  windowClockError d α * Real.sqrt t / (2:ℝ)^d *
      (stableNormalization α * (2:ℝ)^d*t)^(1/α) * ∫ x, |x| ∂μ

theorem stableBoundaryCost_nonneg {μ : Measure ℝ} (ha : 1 < α) (ha2 : α < 2) (ht : 0 ≤ t) :
    0 ≤ stableBoundaryCost d α t μ := by
  unfold stableBoundaryCost windowClockError
  positivity [zero_lt_one.trans ha,stableNormalization_pos ha ha2,integral_nonneg (μ := μ) (fun x : ℝ => abs_nonneg x)]

theorem stable_window_test_boundary {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsStandardStableLaw α μ)
    (hd : 1 ≤ d) (ha : 1 < α) (ha2 : α < 2) (ht : 0 < t) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |stableSmooth μ f (windowClockScale d α (stableNormalization α) R t 0) 0 - ∫ x, f x ∂sharpBoxLaw d α t μ| ≤
      stableBoundaryCost d α t μ * R⁻¹ := by
  let ℓ := windowClockScale d α (stableNormalization α) R t 0
  let σ := (stableNormalization α * (2:ℝ)^d*t)^(1/α)
  have H := (windowStable_wasserstein hd ha ha2 hR ht hμ).2
  have hi := integrable_id_of_standardStableLaw hμ ha
  have him (r : ℝ) : Integrable f (μ.map (r*·)) := by
    let : IsProbabilityMeasure (μ.map (r*·)) := inferInstance
    apply integrable_lipschitz_one _ hf
    exact (integrable_map_measure aestronglyMeasurable_id (measurable_const.mul measurable_id).aemeasurable).mpr (hi.const_mul _)
  have hh := (lipschitz_integral_le_wassersteinOne hf (him ℓ) (him σ)).trans H
  have eq₁ : (∫ x, f x ∂μ.map (ℓ*·)) = stableSmooth μ f ℓ 0 := by
    rw [integral_map (by fun_prop : AEMeasurable (ℓ*·) μ) hf.continuous.aestronglyMeasurable,stableSmooth]
    simp only [zero_add]
  rw [eq₁] at hh
  have eh : windowClockError d α * Real.sqrt t / ((2:ℝ)^d*R) * σ * (∫ x, |x| ∂μ) =
      stableBoundaryCost d α t μ * R⁻¹ := by dsimp [stableBoundaryCost,σ]; ring
  rw [eh] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (stableBoundaryCost_nonneg ha ha2 ht.le) (inv_nonneg.mpr hR.le))).mp hh

/-- Eliminate the lower mark threshold from an estimate valid for every 0<a≤1. -/
theorem le_of_cutoff_errors (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (ht : 0 ≤ t) {p C A B : ℝ} (hp : α < p)
    (h : ∀ a, 0 < a → a ≤ 1 → A ≤ B + windowSmallMarkError N P α β R t a + C*a^(p-α)) : A ≤ B := by
  have he := windowSmallMarkError_tendsto (R := R) hN hα hα2 hd hβ ht
  have hpow : Tendsto (fun a : ℝ => a^(p-α)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      ((Real.continuousAt_rpow_const 0 (p-α) (Or.inr (sub_nonneg.mpr hp.le))).tendsto.mono_left nhdsWithin_le_nhds)
  have hl := ((tendsto_const_nhds (x := B)).add he).add (hpow.const_mul C)
  simp only [add_zero,mul_zero] at hl
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with a ha ha'
  exact h a ha ha'.le

end StablePAM.SectionFour
