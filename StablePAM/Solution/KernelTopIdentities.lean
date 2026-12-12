import StablePAM.Solution.KernelIdentities

/-! Kernel identities for the interval (a,∞). -/
open MeasureTheory ProbabilityTheory ENNReal
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- The point-source field with no upper mark cutoff. -/
noncomputable def cutoffKernelTop (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ))) (s : ℝ)
    (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  solK heat (weightTop β a) (massTop α β a) m (s,y) q

/-- The flat cut-off field is the spatial integral of the point-source kernel. -/
theorem cutoffSolTop_from_kernel (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ))) [SFinite m]
    (q : ℝ × (Fin d → ℝ)) (hq : 0 < q.1) :
    cutoffSolTop α β a m q = ∫⁻ y, cutoffKernelTop α β a m 0 y q :=
  sol_from_kernel heat (weightTop β a) 0 isTransitionDensity_heat (measurable_weightTop _ _) _ m q hq

/-- Equation (2.13), for every fixed splitting time and pair of endpoints. -/
theorem ae_cutoffKernelTop_composition (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {a l s : ℝ} (ha : 0 < a) (hs : l < s)
    (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : s < q.1) :
    ∀ᵐ ω ∂P, cutoffKernelTop α β a (N ω) l y q =
      ∫⁻ v, cutoffKernelTop α β a (N ω) l y (s,v) * cutoffKernelTop α β a (N ω) s v q :=
  ae_sol_propagation heat (weightTop β a) l _ hN isTransitionDensity_heat (measurable_weightTop _ _)
    (isHarmonic_heat l y) (massTop_nonneg hα hβ ha) (lintegral_weightTop hα hβ ha) hs q hq
    ENNReal.ofReal_ne_top

/-- Equation (2.14) with flat initial data, including the initial splitting time. -/
theorem ae_cutoffSolTop_propagation (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (q : ℝ × (Fin d → ℝ)) (hq : s < q.1) :
    ∀ᵐ ω ∂P, cutoffSolTop α β a (N ω) q =
      ∫⁻ v, cutoffSolTop α β a (N ω) (s,v) * cutoffKernelTop α β a (N ω) s v q := by
  rcases hs.eq_or_lt with rfl | h
  · apply ae_of_all
    intro ω
    rw [cutoffSolTop_from_kernel α β a (N ω) q hq]
    apply lintegral_congr
    intro v
    have hz : cutoffSolTop α β a (N ω) (0,v) = 1 := by
      unfold cutoffSolTop sol
      simp only [sub_self,mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
      rw [tsum_eq_single 0]
      · rfl
      · intro n hn
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [chain,link,show ∀ u : ℝ, ¬ (0 < u ∧ u < 0) from fun u h => (lt_asymm h.1 h.2)]
    rw [hz,one_mul]
  · exact ae_sol_propagation heat (weightTop β a) 0 _ hN isTransitionDensity_heat
      (measurable_weightTop _ _) (isHarmonic_one 0) (massTop_nonneg hα hβ ha)
      (lintegral_weightTop hα hβ ha) h q hq ENNReal.one_ne_top

end StablePAM
