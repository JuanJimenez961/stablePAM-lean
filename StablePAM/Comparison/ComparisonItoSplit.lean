import StablePAM.Comparison.ComparisonItoMarks
import StablePAM.Comparison.ComparisonT1
import StablePAM.Comparison.ComparisonT2

/-! Splitting the generator over the three mark ranges and centering its coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

noncomputable abbrev slabMeasure (d : ℕ) (t : ℝ) : Measure (ℝ × (Fin d → ℝ)) :=
  (volume.restrict (Ioo 0 t)).prod volume

noncomputable def markRow (α β a b R t : ℝ) (I : Set ℝ) (v : ℝ → ℝ → ℝ)
    (n : Measure (WindowAtom d)) (q : ℝ × (Fin d → ℝ)) :=
  ∫ z in I, jumpRemainder (v q.1) (compensatedM α β a b R t q.1 n)
    (comparisonKappa d α R t q * (cutoffSol α β a b n q).toReal * z) ∂levyMeasure α

theorem levy_three_mark_ranges {F : ℝ → ℝ} (hf : Integrable F (levyMeasure α))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ z in Ioc a b, F z ∂levyMeasure α) + (∫ z in Ioc 0 a, F z ∂levyMeasure α) +
      (∫ z in Ioi b, F z ∂levyMeasure α) = (∫ z, F z ∂levyMeasure α) := by
  have hdis : Disjoint (Ioc 0 a) (Ioc a b) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂.1
  have hdis' : Disjoint (Ioc 0 b) (Ioi b) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  have he : Ioi (0:ℝ) =ᵐ[levyMeasure α] univ := ae_eq_univ.mpr (ae_pos_levyMeasure α)
  rw [add_comm (∫ z in Ioc a b, _ ∂_),← setIntegral_union hdis measurableSet_Ioc hf.integrableOn hf.integrableOn,
    show Ioc 0 a ∪ Ioc a b = Ioc 0 b by ext; simp; grind,
    ← setIntegral_union hdis' measurableSet_Ioi hf.integrableOn hf.integrableOn,
    show Ioc 0 b ∪ Ioi b = Ioi 0 by ext; simp; grind,
    setIntegral_congr_set he,setIntegral_univ]

theorem markRow_three (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) {v h : ℝ → ℝ → ℝ}
    {n : Measure (WindowAtom d)} {q : ℝ × (Fin d → ℝ)} (hv : Measurable (v q.1))
    (hgen : ∀ x, oneSidedGenerator α (v q.1) x = h q.1 x)
    (hint : ∀ x c, 0 ≤ c → Integrable (fun z => jumpRemainder (v q.1) x (c*z)) (levyMeasure α)) :
    let X := compensatedM α β a b R t q.1 n
    let U := (cutoffSol α β a b n q).toReal
    let row := fun I => markRow α β a b R t I v n q
    row (Ioc a b) + row (Ioc 0 a) + row (Ioi b) =
      comparisonWeight d α R t q * (((markPsi α U) * h q.1 X) +
        α*((U-1)*h q.1 X) + h q.1 X) := by
  let X := compensatedM α β a b R t q.1 n
  let U := (cutoffSol α β a b n q).toReal
  let K := comparisonKappa d α R t q
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := comparisonKappa_nonneg .. 
  have hi := hint X (K*U) (mul_nonneg hK hU)
  have he := levy_three_mark_ranges hi ha hab
  rw [integral_jumpRemainder hα (mul_nonneg hK hU) hv,hgen,
    Real.mul_rpow hK hU,show K^α = _ from comparisonKappa_rpow d α R t q] at he
  change _ = comparisonWeight d α R t q * (markPsi α U * h q.1 X + α*((U-1)*h q.1 X) + h q.1 X)
  refine he.trans ?_
  unfold markPsi
  ring

/-- The spatial integral of the real window density is the deterministic clock at each
interior time. Finiteness is established before applying the real-valued identity. -/
theorem integral_comparisonWeight {s : ℝ} (hα : 1 ≤ α) (hR : 0 < R) (hs : s ∈ Ioo 0 t) :
    ∫ y : Fin d → ℝ, comparisonWeight d α R t (s,y) = windowClockDensity d α R t s := by
  have hm := (measurable_comparisonWeight (d := d) (α := α) (R := R) (t := t)).comp
    (measurable_const.prodMk measurable_id : Measurable fun y : Fin d → ℝ => (s,y))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => comparisonWeight_nonneg _) hm.aestronglyMeasurable,
    lintegral_comparisonWeight hα hR hs,ENNReal.toReal_ofReal]
  unfold windowClockDensity
  split_ifs <;> positivity

theorem comparison_drift_eq (hα : 1 ≤ α) (hR : 0 < R) (W : WindowItoFamily t)
    {h : ℝ → ℝ → ℝ} (hPDE : ∀ s ∈ Ioo 0 t, ∀ x, W.vs s x = -windowClockDensity d α R t s * h s x)
    (hF : Integrable (fun v : Ω × ℝ => W.vs v.2 (compensatedM α β a b R t v.2 (N v.1)))
      (P.prod (volume.restrict (Ioo 0 t))))
    (hI : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      h v.1.1 (compensatedM α β a b R t v.1.1 (N v.2))) ((slabMeasure d t).prod P)) :
    (∫ ω, ∫ s in Ioo 0 t, W.vs s (compensatedM α β a b R t s (N ω)) ∂volume ∂P) =
      -comparisonIntegral P d α R t (fun q ω => h q.1 (compensatedM α β a b R t q.1 (N ω))) := by
  let X := fun s ω => compensatedM α β a b R t s (N ω)
  rw [integral_integral_swap (f := fun ω s => W.vs s (X s ω)) hF,
    comparisonIntegral_fubini (X := fun q ω => h q.1 (X q.1 ω)) hI,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := t))] with s hs
  change (∫ ω, W.vs s (X s ω) ∂P) = -(∫ y : Fin d → ℝ, comparisonWeight d α R t (s,y) * (∫ ω, h s (X s ω) ∂P))
  simp only [hPDE s hs,integral_const_mul,integral_mul_const,integral_comparisonWeight hα hR hs,neg_mul,integral_neg]

end StablePAM.SectionFour
