import StablePAM.Noise.WindowStableAmplitude
import StablePAM.Noise.DeterministicStableLaw
import StablePAM.Comparison.WindowTransport

/-! Construction and law identification of the actual Poisson integrals in the boundary comparison. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

/-- An L¹ version of the stable noise integral, defined by compensation and
lower mark cutoffs on the specified noise space. -/
structure IsDetStableIntegral (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α : ℝ) (g : SpaceTime d → ℝ) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  integrable : Integrable X P
  cutoff_l1 : Tendsto (fun a => eLpNorm (fun ω => detMarkIntegral α g (Ioi a) (N ω)-X ω) 1 P) (𝓝[>] 0) (𝓝 0)

theorem IsDetStableIntegral.inMeasure {g : SpaceTime d → ℝ} {X : Ω → ℝ} (hX : IsDetStableIntegral N P α g X) :
    TendstoInMeasure P (fun a ω => detMarkIntegral α g (Ioi a) (N ω)) (𝓝[>] 0) X :=
  tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top hX.cutoff_l1

theorem IsDetStableIntegral.ae_unique {g : SpaceTime d → ℝ} {X Y : Ω → ℝ}
    (hX : IsDetStableIntegral N P α g X) (hY : IsDetStableIntegral N P α g Y) : X =ᵐ[P] Y :=
  tendstoInMeasure_ae_unique hX.inMeasure hY.inMeasure

namespace SectionFour
variable {R t : ℝ}

/-- Both window integrals are realized on the original noise. The first is the smoothed
window integral and the second is the normalized integral over the sharp cube. -/
theorem exists_window_stable_integrals {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlaw : IsStandardStableLaw α μ) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hR : 0 < R) (ht : 0 < t) :
    ∃ X Z : Ω → ℝ, IsDetStableIntegral N P α (heatStableAmplitude d α R t) X ∧
      IsDetStableIntegral N P α (sharpStableAmplitude d α R t) Z ∧
      P.map X = μ.map (windowClockScale d α (stableNormalization α) R t 0 * ·) ∧
      P.map Z = μ.map (((stableNormalization α*(2:ℝ)^d*t)^(1/α)) * ·) := by
  let p := (α+2)/2
  have hp : α < p := by dsimp [p]; linarith
  have hp2 : p < 2 := by dsimp [p]; linarith
  have ha0 := zero_lt_one.trans ha
  obtain ⟨X,hXm,hXi,hXl,_,hX⟩ := exists_detStableIntegral hlaw hN ha hp hp2
    (measurable_heatStableAmplitude (d := d) (α := α) (R := R) (t := t)) heatStableAmplitude_nonneg
    (by simpa only [Real.rpow_one] using integrable_heatStableAmplitude_rpow (d := d) (α := α) (t := t) hR (le_refl (1:ℝ)))
    (integrable_heatStableAmplitude_rpow hR ha.le) (integrable_heatStableAmplitude_rpow hR (ha.trans hp).le)
  obtain ⟨Z,hZm,hZi,hZl,_,hZ⟩ := exists_detStableIntegral hlaw hN ha hp hp2
    (measurable_sharpStableAmplitude (d := d) (α := α) (R := R) (t := t)) (sharpStableAmplitude_nonneg hR.le)
    (by simpa only [Real.rpow_one] using integrable_sharpStableAmplitude_rpow (d := d) (t := t) ha0 hR zero_lt_one)
    (integrable_sharpStableAmplitude_rpow ha0 hR ha0) (integrable_sharpStableAmplitude_rpow ha0 hR (ha0.trans hp))
  rw [integral_heatStableAmplitude_alpha ha.le hR] at hX
  rw [integral_sharpStableAmplitude_alpha ha0 hR ht.le,← mul_assoc] at hZ
  exact ⟨X,Z,⟨hXm,hXi,hXl⟩,⟨hZm,hZi,hZl⟩,hX,hZ⟩

/-- Equation (4.7) for the actual compensated integrals in any measurable L¹ versions.
The sharp radius is arbitrary, including the manuscript's fixed unit cube. -/
theorem stable_integrals_boundary {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlaw : IsStandardStableLaw α μ) (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (ha : 1 < α) (ha2 : α < 2) (hR : 0 < R) (ht : 0 < t) {R' : ℝ} (hR' : 0 < R')
    {X Z : Ω → ℝ} (hX : IsDetStableIntegral N P α (heatStableAmplitude d α R t) X)
    (hZ : IsDetStableIntegral N P α (sharpStableAmplitude d α R' t) Z) :
    let σ := (stableNormalization α*(2:ℝ)^d*t)^(1/α)
    wassersteinOne (P.map X) (P.map Z) = ENNReal.ofReal ((1-windowScaleRatio d α R t)*σ*(∫ x, |x| ∂μ)) ∧
    wassersteinOne (P.map X) (P.map Z) ≤
      ENNReal.ofReal ((windowClockError d α*Real.sqrt t/((2:ℝ)^d*R))*σ*(∫ x, |x| ∂μ)) := by
  obtain ⟨X',_,hX',_,hl,_⟩ := exists_window_stable_integrals hlaw hN ha ha2 hR ht
  obtain ⟨_,Z',_,hZ',_,hr⟩ := exists_window_stable_integrals hlaw hN ha ha2 hR' ht
  dsimp only
  rw [Measure.map_congr (hX.ae_unique hX'),Measure.map_congr (hZ.ae_unique hZ'),hl,hr]
  exact windowStable_wasserstein hd ha ha2 hR ht hlaw

end SectionFour
end StablePAM
