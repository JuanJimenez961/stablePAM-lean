import StablePAM.Main.ManuscriptMain
import StablePAM.Main.WassersteinTheorem

/-! Independent statement checks for Theorem 1.1 of the manuscript.
Run `lake env lean scripts/checks/MainTheorem.lean` in the Lean project. -/

open Filter Set ProbabilityTheory MeasureTheory
open scoped Topology ENNReal
open StablePAM StablePAM.SectionFour
namespace Theorem11Review

/-- Lebesgue integral over the cube, centered before integration. -/
noncomputable def average {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (N : Kernel Ω (Atom (Fin d → ℝ))) (α t : ℝ) (β : ℝ → ℝ) (R : ℝ) (ω : Ω) : ℝ :=
  R ^ (-(d : ℝ) / α) / β R *
    ∫ x in Icc (fun _ => -R) (fun _ => R), uStar α (β R) (N ω) (t, x) - 1

/-- Check the printed reciprocal convention on the manuscript's positive radii. -/
example {R b α : ℝ} (d : ℕ) (hR : 0 < R) :
    R ^ (-(d : ℝ) / α) / b = 1 / (b * R ^ ((d : ℝ) / α)) := by
  rw [neg_div, Real.rpow_neg hR.le]
  simp [div_eq_mul_inv]

/-- Choose the rate constant before the probability model and the target before the
coupling path. Check the two claims on the same actual average and target. -/
theorem manuscript_claims {d : ℕ} (hd : 0 < d) {α t : ℝ}
    (hα : 1 < α) (hupper : α < min 2 (1 + 2 / (d : ℝ))) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (N : Kernel Ω (Atom (Fin d → ℝ))) [IsSFiniteKernel N],
      SatisfiesMecke N P (intensity d α) →
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P α
        (((Ioo 0 t) ×ˢ (Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)))).indicator (fun _ => 1)) Z ∧
    ∀ (β : ℝ → ℝ), (∀ R, Real.exp 1 ≤ R → 0 < β R) →
      (∃ B : ℝ, ∀ R, Real.exp 1 ≤ R → β R ≤ B) →
      (TendstoInDistribution (average N α t β) atTop Z (fun _ => P) P ↔
        Tendsto (fun R => β R ^ α * Real.log R) atTop (𝓝 0)) ∧
      (Tendsto (fun R => β R ^ α * Real.log R) atTop (𝓝 0) →
        ∀ᶠ R in atTop, wassersteinOne (P.map (average N α t β R)) (P.map Z) ≤
          ENNReal.ofReal (C * (β R ^ α * Real.log R + R⁻¹))) := by
  obtain ⟨ha2, had⟩ := lt_min_iff.mp hupper
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsub : (d : ℝ) * (α - 1) / 2 < 1 := by
    have h := (lt_div_iff₀ hd').mp (show α - 1 < 2 / (d : ℝ) by linarith)
    linarith [mul_comm (α - 1) (d : ℝ)]
  obtain ⟨_, C, c₀, R₀, _, hC, hc₀, _, bound⟩ :=
    two_sided_wasserstein_stable_noise hd hα ha2 hsub ht
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ N _ hN
  obtain ⟨Z, hZ, hW⟩ := bound hN
  have hamp : sharpStableAmplitude d α 1 t = rawCubeAmplitude d 1 t := by
    rw [sharpStableAmplitude_eq_const_mul_rawCube]
    simp
  rw [hamp] at hZ
  refine ⟨Z, hZ, ?_⟩
  rintro β hpos ⟨B, hB⟩
  have hβ : ∀ᶠ R in atTop, 0 < β R ∧ β R ≤ B :=
    (eventually_ge_atTop (Real.exp 1)).mono fun R hR => ⟨hpos R hR, hB R hR⟩
  obtain ⟨Z', hZ', hequiv⟩ := spatial_average_stable_iff hN hd hα ha2 hsub ht hβ
  have heq := hZ'.ae_unique hZ
  constructor
  · constructor
    · intro h
      exact hequiv.mp (h.congr (fun _ => Filter.EventuallyEq.rfl) heq.symm)
    · intro h
      exact (hequiv.mpr h).congr (fun _ => Filter.EventuallyEq.rfl) heq
  · intro hrate
    have hsmall := (hrate.eventually (gt_mem_nhds hc₀)).mono fun _ h => h.le
    filter_upwards [eventually_ge_atTop R₀, hβ, hsmall,
      eventually_coupling_le_one hα (hβ.mono fun _ h => h.1) hsmall] with R hR hb hs hb1
    have havg := fullWindowAverage_eq_centered_integral_ae (R := R) hN hα ha2 hsub hb.1.le ht.le
    exact (Measure.map_congr havg) ▸ (hW hb.1 hb1 hR hs).2

#print axioms Theorem11Review.manuscript_claims

/-- In two dimensions at time three, the control volume of the unit-radius box
is twelve. Test the law of the actual compensated integral at frequency one. -/
theorem target_volume_check {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 (3/2))) {Z : Ω → ℝ}
    (hZ : IsDetStableIntegral N P (3/2) (rawCubeAmplitude 2 1 3) Z) :
    ‖charFun (P.map Z) 1‖ = Real.exp (-(12 * stableNormalization (3/2))) ∧
      ‖charFun (P.map Z) 1‖ < 1 := by
  have h₁ : (1 : ℝ) < 3/2 := by norm_num
  have h₂ : (3/2 : ℝ) < 2 := by norm_num
  have hlaw := isStandardStableLaw_standardStableLaw h₁ h₂
  obtain ⟨_, Z', _, hZ', _, hmap⟩ := exists_window_stable_integrals hlaw hN h₁ h₂
    (R := 1) zero_lt_one (t := 3) (by norm_num)
  rw [sharpStableAmplitude_eq_const_mul_rawCube] at hZ'
  simp only [Real.one_rpow, one_mul] at hZ'
  have hc := stableNormalization_pos h₁ h₂
  have hmass : 0 ≤ stableNormalization (3/2) * (2:ℝ)^2 * 3 := by positivity
  have he : ‖charFun (P.map Z) 1‖ = Real.exp (-(12 * stableNormalization (3/2))) := by
    rw [Measure.map_congr (hZ.ae_unique hZ'), hmap, charFun_map_mul, mul_one,
      norm_charFun_standardStableLaw hlaw, abs_of_nonneg (Real.rpow_nonneg hmass _),
      ← Real.rpow_mul hmass, one_div_mul_cancel (by norm_num : (3/2:ℝ) ≠ 0), Real.rpow_one]
    ring_nf
  exact ⟨he, he.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))⟩

#print axioms Theorem11Review.target_volume_check
end Theorem11Review
