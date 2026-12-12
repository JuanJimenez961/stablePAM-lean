import Mathlib.Probability.Independence.Basic

/-! Conditional event estimates for independent noise restrictions. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

/-- Freezing one of two independent random elements, even when the second event
also depends on the value of the frozen element. -/
theorem probability_freeze_independent {Ω S T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {Y : Ω → T}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {A : Set S} {B : Set (S × T)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P ((X ⁻¹' A) ∩ (fun ω => (X ω,Y ω)) ⁻¹' B)
      = ∫⁻ x in A, P.map Y (Prod.mk x ⁻¹' B) ∂P.map X := by
  classical
  let C := (A ×ˢ (univ : Set T)) ∩ B
  have hC : MeasurableSet C := (hA.prod MeasurableSet.univ).inter hB
  have hpre : ((X ⁻¹' A) ∩ (fun ω => (X ω,Y ω)) ⁻¹' B) = (fun ω => (X ω,Y ω)) ⁻¹' C := by
    ext ω; simp [C]
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hC,
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prod_apply hC,
    ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · simp [C,preimage_inter,hx]
  · simp [C,preimage_inter,hx]

/-- A uniform conditional success probability times the probability of a raw cell
gives a lower bound for a qualified cell. -/
theorem probability_freeze_independent_lower {Ω S T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {Y : Ω → T}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {A : Set S} {B : Set (S × T)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {p : ℝ≥0∞} (h : ∀ x ∈ A, p ≤ P.map Y (Prod.mk x ⁻¹' B)) :
    p * P (X ⁻¹' A) ≤ P ((X ⁻¹' A) ∩ (fun ω => (X ω,Y ω)) ⁻¹' B) := by
  rw [probability_freeze_independent hX hY hind hA hB, ← Measure.map_apply hX hA,
    ← setLIntegral_const]
  apply lintegral_mono_ae
  exact (ae_restrict_mem hA).mono h

end StablePAM
