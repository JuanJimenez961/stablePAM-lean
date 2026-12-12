import StablePAM.Comparison.ComparisonTransportRates
import StablePAM.Noise.WindowStableIntegral

/-! Theorem 1.2 with the target realized by the compensated noise of the same model. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StablePAM.SectionFour

/-- The target is the actual compensated stable integral over (0,t) × [-1,1]ᵈ.
For each model a single realization Z works simultaneously for every R and β. -/
theorem two_sided_wasserstein_stable_noise_bounded {Λ : ℝ} {d : ℕ} (hd : 1 ≤ d) {α t : ℝ}
    (hα : 1 < α) (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hΛ : 0 ≤ Λ) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P α (sharpStableAmplitude d α 1 t) Z ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → β^α*Real.log R ≤ Λ →
      let D := wassersteinOne (P.map (fun ω => fullWindowAverage α β R t (N ω))) (P.map Z)
      ENNReal.ofReal (c*(β^α*Real.log R)-C*R^(-(1:ℝ)/2)) ≤ D ∧
      D ≤ ENNReal.ofReal (C*(β^α*Real.log R+R⁻¹)) := by
  obtain ⟨c,C,R₀,hc,hC,hR₀,H⟩ := window_two_sided_wasserstein_bounded hd hα hα2 hda ht hΛ
  refine ⟨c,C,R₀,hc,hC,hR₀,?_⟩
  intro Ω hΩ P hP N hN hM
  obtain ⟨_,Z,_,hZ,_,he⟩ := exists_window_stable_integrals
    (isStandardStableLaw_standardStableLaw hα hα2) hM hα hα2 zero_lt_one ht
  refine ⟨Z,hZ,?_⟩
  intro β R hβ hβ1 hR hbudget
  dsimp only
  rw [he]
  exact H hβ hβ1 hR hbudget hM

/-- Specialization to the manuscript’s small-budget range. -/
theorem two_sided_wasserstein_stable_noise {d : ℕ} (hd : 1 ≤ d) {α t : ℝ}
    (hα : 1 < α) (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) :
    ∃ c C c₀ R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P α (sharpStableAmplitude d α 1 t) Z ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → β^α*Real.log R ≤ c₀ →
      let D := wassersteinOne (P.map (fun ω => fullWindowAverage α β R t (N ω))) (P.map Z)
      ENNReal.ofReal (c*(β^α*Real.log R)-C*R^(-(1:ℝ)/2)) ≤ D ∧
      D ≤ ENNReal.ofReal (C*(β^α*Real.log R+R⁻¹)) := by
  obtain ⟨c,C,R₀,hc,hC,hR,H⟩ := two_sided_wasserstein_stable_noise_bounded hd hα hα2 hda ht (comparisonBudget_pos hα).le
  exact ⟨c,C,comparisonBudget d α,R₀,hc,hC,comparisonBudget_pos hα,hR,H⟩

end StablePAM.SectionFour
