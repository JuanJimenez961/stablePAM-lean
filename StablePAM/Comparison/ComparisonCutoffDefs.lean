import StablePAM.Comparison.ComparisonIntegral
import StablePAM.Comparison.ComparisonMarks

/-! The window kernel and probability-first signed cutoff terms E_a and E_b in (4.9). -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM.SectionFour
open WindowFubini

noncomputable def comparisonKappa (d : ℕ) (α R t : ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ :=
  (ENNReal.ofReal (R^(-(d:ℝ)/α)) * phi (boxMeasure d R) t q.1 q.2).toReal

theorem comparisonKappa_nonneg (d : ℕ) (α R t : ℝ) (q : ℝ × (Fin d → ℝ)) :
    0 ≤ comparisonKappa d α R t q := ENNReal.toReal_nonneg

theorem measurable_comparisonKappa (d : ℕ) (α R t : ℝ) :
    Measurable (comparisonKappa d α R t) :=
  (measurable_const.mul (phi_meas (boxMeasure d R) t)).ennreal_toReal

theorem comparisonKappa_rpow (d : ℕ) (α R t : ℝ) (q : ℝ × (Fin d → ℝ)) :
    comparisonKappa d α R t q ^ α = comparisonWeight d α R t q := ENNReal.toReal_rpow ..

noncomputable def comparisonMarkError {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω) (α β a b R t : ℝ)
    (I : Set ℝ) (v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ ω, ∫ q, ∫ z in I, jumpRemainder (v q.1) (compensatedM α β a b R t q.1 (N ω))
    (comparisonKappa d α R t q * (cutoffSol α β a b (N ω) q).toReal*z) ∂levyMeasure α
    ∂((volume.restrict (Ioo 0 t)).prod volume) ∂P

end StablePAM.SectionFour
