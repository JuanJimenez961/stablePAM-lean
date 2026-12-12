import StablePAM.Comparison.ComparisonCutoffDefs
import StablePAM.Comparison.ComparisonT1
import StablePAM.Noise.StableSmoothing
import Mathlib.Analysis.Convex.Deriv

/-! Signs of the Taylor, cutoff and nonlinear terms for convex tests in Lemma 4.2. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal
namespace StablePAM

theorem jumpRemainder_nonneg_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {x : ℝ} (hd : DifferentiableAt ℝ f x) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ jumpRemainder f x c := by
  rcases hc.eq_or_lt with rfl | h
  · simp [jumpRemainder]
  · have H := hf.deriv_le_slope (mem_univ x) (mem_univ (x+c)) (lt_add_of_pos_right _ h) hd
    rw [slope_def_field,add_sub_cancel_left] at H
    have HH := (le_div_iff₀ h).mp H
    dsimp [jumpRemainder]; linarith

theorem oneSidedGenerator_nonneg_of_convex {α : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {x : ℝ} (hd : DifferentiableAt ℝ f x) : 0 ≤ oneSidedGenerator α f x :=
  integral_nonneg_of_ae ((ae_pos_levyMeasure α).mono fun _ hz => jumpRemainder_nonneg_of_convex hf hd hz.le)

theorem stableSmooth_convex {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hlaw : IsStandardStableLaw α μ)
    (ha : 1 < α) {f : ℝ → ℝ} (hlip : LipschitzWith 1 f) (hf : ConvexOn ℝ univ f) (σ : ℝ) :
    ConvexOn ℝ univ (stableSmooth μ f σ) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha' hb hab
  simp only [smul_eq_mul,stableSmooth]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((stableSmooth_integrable hlaw ha hlip σ x).const_mul a)
    ((stableSmooth_integrable hlaw ha hlip σ y).const_mul b)]
  apply integral_mono (stableSmooth_integrable hlaw ha hlip σ _) (((stableSmooth_integrable hlaw ha hlip σ x).const_mul a).add
    ((stableSmooth_integrable hlaw ha hlip σ y).const_mul b))
  intro z
  have e := hf.2 (mem_univ (x+σ*z)) (mem_univ (y+σ*z)) ha' hb hab
  simp only [smul_eq_mul] at e
  convert e using 2 <;> linear_combination (norm := ring_nf) -σ*z*hab

namespace SectionFour
attribute [local irreducible] compensatedM cutoffSol comparisonKappa
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α β a b R t : ℝ}

theorem comparisonMarkError_nonneg {v : ℝ → ℝ → ℝ} (hf : ∀ s ∈ Ioo 0 t, ConvexOn ℝ univ (v s))
    (hd : ∀ s ∈ Ioo 0 t, Differentiable ℝ (v s)) (I : Set ℝ) :
    0 ≤ comparisonMarkError N P α β a b R t I v := by
  apply integral_nonneg; intro ω
  apply integral_nonneg_of_ae
  have htime : ∀ᵐ q : ℝ × (Fin d → ℝ) ∂(volume.restrict (Ioo 0 t)).prod volume, q.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [htime] with q hq
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (s := I) (ae_pos_levyMeasure α)] with z hz
  exact jumpRemainder_nonneg_of_convex (hf q.1 hq) (hd q.1 hq _)
    (mul_nonneg (mul_nonneg (comparisonKappa_nonneg ..) ENNReal.toReal_nonneg) hz.le)

theorem comparisonT1_nonneg {h : ℝ → ℝ → ℝ} (ha : 1 ≤ α) (hh : ∀ s ∈ Ioo 0 t, ∀ x, 0 ≤ h s x) :
    0 ≤ comparisonT1 N P α β a b R t h := by
  apply integral_nonneg; intro ω
  apply integral_nonneg_of_ae
  have htime : ∀ᵐ q : ℝ × (Fin d → ℝ) ∂(volume.restrict (Ioo 0 t)).prod volume, q.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioo)
  exact htime.mono fun q hq => mul_nonneg (comparisonWeight_nonneg _)
    (mul_nonneg (markPsi_nonneg ha ENNReal.toReal_nonneg) (hh q.1 hq _))

end SectionFour
end StablePAM
