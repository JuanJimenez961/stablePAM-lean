/-
Resampling one coordinate of an infinite product of probability measures.
-/
import Mathlib.Probability.ProductMeasure

open MeasureTheory ENNReal Function

namespace MeasureTheory

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Replacing the coordinate `i` by an independent sample of `μ i` does not change the
product measure. -/
lemma Measure.infinitePi_prod_map_update (i : ι) :
    ((Measure.infinitePi μ).prod (μ i)).map (fun u : (∀ j, X j) × X i => update u.1 i u.2)
      = Measure.infinitePi μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_update'
    (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  by_cases hi : i ∈ s
  · have hpre : (fun u : (∀ j, X j) × X i => update u.1 i u.2) ⁻¹' (Set.pi s t)
        = (Set.pi (s.erase i) t) ×ˢ (t i) := by
      ext ⟨ω, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have h' := h j hj.2
          rwa [update_of_ne hj.1] at h'
        · have h' := h i hi
          rwa [update_self] at h'
      · rintro ⟨h1, h2⟩ j hj
        by_cases hji : j = i
        · subst hji
          rwa [update_self]
        · rw [update_of_ne hji]
          exact h1 j ⟨hji, hj⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j),
      Finset.prod_erase_mul _ _ hi]
  · have hpre : (fun u : (∀ j, X j) × X i => update u.1 i u.2) ⁻¹' (Set.pi s t)
        = (Set.pi s t) ×ˢ Set.univ := by
      ext ⟨ω, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine forall₂_congr fun j hj => ?_
      rw [update_of_ne (by rintro rfl; exact hi hj)]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one,
      Measure.infinitePi_pi _ (fun j _ => ht j)]

/-- The integral of `H` with respect to the product measure is not changed by resampling the
coordinate `i`. -/
lemma lintegral_infinitePi_update (i : ι) {H : (∀ j, X j) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H ω ∂(Measure.infinitePi μ)
      = ∫⁻ ω, ∫⁻ b, H (update ω i b) ∂(μ i) ∂(Measure.infinitePi μ) := by
  have hc : Measurable fun u : (∀ j, X j) × X i => H (update u.1 i u.2) :=
    hH.comp measurable_update'
  conv_lhs => rw [← Measure.infinitePi_prod_map_update μ i]
  rw [lintegral_map hH measurable_update']
  exact lintegral_prod _ hc.aemeasurable

end MeasureTheory
