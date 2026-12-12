import StablePAM.Comparison.WindowComparisonBounds
import StablePAM.Comparison.ComparisonStableMaster
import StablePAM.Comparison.ComparisonLawTransfer
import StablePAM.Comparison.ComparisonT1Lower
import StablePAM.Comparison.ComparisonT2

/-! Quantitative cutoff comparison and transfer to the sharp stable reference law. -/
open MeasureTheory ProbabilityTheory Set Function ENNReal
namespace StablePAM.SectionFour

noncomputable def comparisonTailCost (d : ℕ) (α t : ℝ) : ℝ :=
  2*(α/(α-1))*(2:ℝ)^d*t + (2:ℝ)^(d+1)*α*t/(α-1)

theorem comparisonTailCost_nonneg (d : ℕ) {α t : ℝ} (ha : 1 < α) (ht : 0 ≤ t) :
    0 ≤ comparisonTailCost d α t := by
  unfold comparisonTailCost; positivity [zero_lt_one.trans ha,sub_pos.mpr ha]

variable {d : ℕ} {α p t K : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Full-law test inequality with the nonlinear term retained. The coefficient of the small-mark
error may depend on both cutoffs b,R, and disappears when a tends to 0 at fixed b,R. -/
theorem comparison_test_rates_bounded {Λ : ℝ} (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {β b R : ℝ}, 0 < β → β ≤ 1 → 1 ≤ b → α*β^α*Real.log b ≤ Λ → windowClockRadius d α t ≤ R →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    ∀ (f : ℝ → ℝ), LipschitzWith 1 f → WindowComparisonBounds d α R t μ f K →
    let gap := (∫ x, f x ∂fullWindowLaw N P α β R t) - ∫ x, f x ∂sharpBoxLaw d α t μ
    let err := C₂*(β*R^(-(d:ℝ)*(α-1)/α)) + comparisonTailCost d α t*(R^((d:ℝ)/α)/b)^(α-1)
      + stableBoundaryCost d α t μ * R⁻¹
    |gap| ≤ C₁*β^α*(1+Real.log b)+err ∧
    ∀ L : ℝ, (∀ a, 0 < a → a ≤ 1 →
      L ≤ comparisonT1 N P α β a b R t (windowStableGenerator d α R t μ f)) → L-err ≤ gap := by
  obtain ⟨C₁,h₁,H₁⟩ := comparisonT1_rate_bounded hd hα hp hp2 hpd ht hK hΛ
  obtain ⟨C₂,h₂,H₂⟩ := comparisonT2_rate_bounded hd hα hp hp2 hpd ht hK hΛ
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  intro β b R hβ hβ1 hb hlog hR Ω _ P _ N _ hN f hf B
  dsimp only
  have hα2 := hp.trans hp2
  have hα0 := zero_lt_one.trans hα
  have hR' : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have hda : (d:ℝ)*(α-1)/2 < 1 := by nlinarith only [hpd,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hp.le)]
  let v := windowStableTest d α R t μ f
  let g := windowStableGenerator d α R t μ f
  have hv : Continuous (uncurry v) := continuous_windowStableTest hd hμ hα hα2 hR' hf
  have hm : Measurable (uncurry g) := measurable_generator_of_continuous hv
  have diff (s : ℝ) (hs : s ∈ Ioo 0 t) : Differentiable ℝ (v s) := fun x =>
    (stableSmooth_space_derivative hμ hα hf (windowClockScale_pos hd hα.le (stableNormalization_pos hα hα2) hR hs.1.le hs.2) x).differentiableAt
  have hlip (s : ℝ) (_ : s ∈ Ioo 0 t) : LipschitzWith 1 (v s) := stableSmooth_lipschitz hμ hα hf _
  have hgLip (s : ℝ) (hs : s ∈ Ioo 0 t) (x z : ℝ) :
      |g s x-g s z| ≤ K*(t-s)^(-1:ℝ)*|x-z| := by
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))] using
      (B.generatorLip s hs).dist_le_mul x z
  obtain ⟨A,hA,HA⟩ := comparisonMarkError_small hα hp hp2 hpd ht hK (zero_lt_one.trans_le hb) hR'
  let F := (∫ x, f x ∂fullWindowLaw N P α β R t) - ∫ x, f x ∂sharpBoxLaw d α t μ
  let E := C₂*(β*R^(-(d:ℝ)*(α-1)/α)) + comparisonTailCost d α t*(R^((d:ℝ)/α)/b)^(α-1) + stableBoundaryCost d α t μ * R⁻¹
  have bd := abs_le.mp (stable_window_test_boundary hμ hd hα hα2 ht hR' hf)
  simp only [stableSmooth,zero_add] at bd
  have H (a : ℝ) (ha : 0<a) (ha1 : a≤1) :
      |F-comparisonT1 N P α β a b R t g| ≤ E + windowSmallMarkError N P α β R t a + A*a^(p-α) := by
    have hab := ha1.trans hb
    have rem := abs_le.mp (cutoff_expectation_removal hN hα hα2 hda hβ hR' ht.le ha hab hf)
    have mas := stable_comparison_identity_of_backward_finite_cutoff hN hd hμ hα hp hp2 hpd hβ hβ1 ha ha1 hb hR ht hf B.backward
    have h2 := abs_le.mp (H₂ hβ hβ1 ha ha1 hb hlog hR' g hm B.generator hgLip hN)
    have sm := (HA hβ.le hβ1 ha hab P N hN v hv.measurable (measurable_deriv_with_param hv) hlip diff
      (fun s hs => B.gradient s ⟨hs.1.le,hs.2⟩)).2
    have lg := (comparisonMarkError_large hN hα hβ.le ha hab hR' ht hv.measurable (measurable_deriv_with_param hv) hlip).2
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff (by positivity)] at sm
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff (by positivity [sub_pos.mpr hα,zero_lt_one.trans_le hb])] at lg
    obtain ⟨s₁,s₂⟩ := abs_le.mp sm
    obtain ⟨l₁,l₂⟩ := abs_le.mp lg
    change _ = comparisonT1 N P α β a b R t g + comparisonT2 N P α β a b R t g - comparisonMarkError N P α β a b R t (Ioc 0 a) v - comparisonMarkError N P α β a b R t (Ioi b) v at mas
    dsimp only [F,E,comparisonTailCost]
    apply abs_le.mpr; constructor <;> linarith only [mas,bd.1,bd.2,rem.1,rem.2,h2.1,h2.2,s₁,s₂,l₁,l₂]
  constructor
  · apply le_of_cutoff_errors (R := R) hN hα hα2 hda hβ.le ht.le hp (C := A)
    intro a ha ha1
    have hh := H a ha ha1
    have h1 := H₁ hβ hβ1 ha ha1 hb hlog hR' g hm B.generator hN
    have tri := abs_add_le (F-comparisonT1 N P α β a b R t g) (comparisonT1 N P α β a b R t g)
    rw [sub_add_cancel] at tri
    change |F| ≤ _+E+_+_
    linarith only [hh,h1,tri]
  · intro L hL
    apply le_of_cutoff_errors (R := R) hN hα hα2 hda hβ.le ht.le hp (C := A)
    intro a ha ha1
    have hh := (abs_le.mp (H a ha ha1)).1
    have h := hL a ha ha1
    change L-E ≤ F+_+_
    change L ≤ comparisonT1 N P α β a b R t g at h
    linarith only [hh,h]

/-- Unit-budget specialization. -/
theorem comparison_test_rates (hd : 1 ≤ d) (hμ : IsStandardStableLaw α μ) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {β b R : ℝ}, 0 < β → β ≤ 1 → 1 ≤ b → α*β^α*Real.log b ≤ 1 → windowClockRadius d α t ≤ R →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    ∀ (f : ℝ → ℝ), LipschitzWith 1 f → WindowComparisonBounds d α R t μ f K →
    let gap := (∫ x, f x ∂fullWindowLaw N P α β R t) - ∫ x, f x ∂sharpBoxLaw d α t μ
    let err := C₂*(β*R^(-(d:ℝ)*(α-1)/α)) + comparisonTailCost d α t*(R^((d:ℝ)/α)/b)^(α-1)
      + stableBoundaryCost d α t μ * R⁻¹
    |gap| ≤ C₁*β^α*(1+Real.log b)+err ∧
    ∀ L : ℝ, (∀ a, 0 < a → a ≤ 1 →
      L ≤ comparisonT1 N P α β a b R t (windowStableGenerator d α R t μ f)) → L-err ≤ gap :=
  comparison_test_rates_bounded hd hμ hα hp hp2 hpd ht hK zero_le_one

end StablePAM.SectionFour
