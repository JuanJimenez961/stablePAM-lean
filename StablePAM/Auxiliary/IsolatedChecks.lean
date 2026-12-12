import StablePAM.Moments.GeneralMoment
import StablePAM.Comparison.RetainedMarks

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace StablePAM.IsolatedChecks

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- A jointly measurable representative of the fixed-endpoint cutoff limit. -/
theorem exists_measurable_version (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) :
    ∃ u : (ℝ × (Fin d → ℝ)) × Ω → ℝ, Measurable u ∧
      ∀ q, 0 ≤ q.1 → (fun ω => u (q, ω)) =ᵐ[P] solLimit N α β P q := by
  let f (k : ℕ) (v : (ℝ × (Fin d → ℝ)) × Ω) :=
    (cutoffSolTop α β (invLevel k) (N v.2) v.1).toReal
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_cutoffSolTop (N := N) (α := α) (β := β) (a := invLevel k)).ennreal_toReal
  refine ⟨fun v => liminf (fun k => f k v) atTop, Measurable.liminf hf, ?_⟩
  intro q hq
  filter_upwards [ae_tendsto_seqLimit hM hα hβ invLevel_pos invLevel_anti hq] with ω hω
  exact hω.liminf_eq

/-- Critical mark moment from the paragraph preceding Proposition 2.6. -/
theorem critical_mark_moment {α β b : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hb : 1 ≤ b) :
    ∫⁻ z, weight β 1 b z ^ α ∂levyMeasure α =
      ENNReal.ofReal (α * β ^ α * Real.log b) := by
  simpa using critical_mark_band hα hβ zero_lt_one hb

/-- The remaining subunit-moment bound in the existence theorem. -/
theorem subunit_moment (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (solLimit N α β P q ω) ^ e ∂P ≤ 1 := by
  obtain ⟨u, hu, hmod⟩ := exists_measurable_version hM hα hβ
  have hs : Measurable (fun ω => u (q, ω)) := hu.comp (measurable_const.prodMk measurable_id)
  obtain ⟨_, hi, hpos, hm⟩ := tendsto_cutoffSolTop hM hα hα2 hd hβ q hq
  have heq := hmod q hq
  have hui := hi.congr heq.symm
  have hup : 0 ≤ᵐ[P] (fun ω => u (q, ω)) := by
    filter_upwards [heq, hpos] with ω hω hp using hω.symm ▸ hp
  have hm' : ∫⁻ ω, ENNReal.ofReal (u (q, ω)) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hui hup, integral_congr_ae heq, hm,
      ENNReal.ofReal_one]
  have hrewrite : (∫⁻ ω, ENNReal.ofReal (solLimit N α β P q ω) ^ e ∂P) =
      ∫⁻ ω, ENNReal.ofReal (u (q, ω)) ^ e ∂P := by
    apply lintegral_congr_ae
    filter_upwards [heq] with ω hω using congrArg (fun v => ENNReal.ofReal v ^ e) hω.symm
  rw [hrewrite]
  rcases he1.lt_or_eq with hlt | rfl
  · simpa [hm'] using lintegral_rpow_le_rpow_lintegral_mul (μ := P)
      (ENNReal.measurable_ofReal.comp hs) he hlt
  · simp [hm']

end StablePAM.IsolatedChecks

#print axioms StablePAM.IsolatedChecks.exists_measurable_version
#print axioms StablePAM.IsolatedChecks.critical_mark_moment
#print axioms StablePAM.IsolatedChecks.subunit_moment
