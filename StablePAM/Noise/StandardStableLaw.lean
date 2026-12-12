import StablePAM.Noise.StableLatticeLaw
import StablePAM.Noise.StableLatticeLimit
import StablePAM.Noise.StableLawLimit
import StablePAM.Noise.StableRescaling
import StablePAM.Noise.StableGenerator

/-! Construction of the normalized totally skewed stable law and application to (4.22)–(4.23). -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace StablePAM

/-- The standard spectrally positive stable characteristic function determines an
existing probability measure. The construction takes a weak limit of discrete laws. -/
theorem exists_unique_standardStableLaw {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    ∃! μ : ProbabilityMeasure ℝ, IsStandardStableLaw α (μ : Measure ℝ) := by
  let h := stableLatticeStep α
  let q := fun n => Real.exp (-(h n)^2)
  have hx (n : ℕ) : ∃ μ : ProbabilityMeasure ℝ, ∀ t,
      charFun (μ : Measure ℝ) t = stableLatticePhi α (q n) (h n) t :=
    exists_stable_lattice_law ha ha2 (Real.exp_pos _) (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (sq_pos_of_pos (stableLatticeStep_pos α n)))) (stableLatticeStep_pos α n)
  choose μ hμ using hx
  let φ := fun t : ℝ => Complex.exp ((-((t:ℂ)*Complex.I))^(α:ℂ)/(α:ℂ))
  have hc : ContinuousAt φ 0 := by
    let Z := fun t : ℝ => -((t:ℂ)*Complex.I)
    have hz : ContinuousAt Z 0 := by unfold Z; fun_prop
    have hp := (Complex.continuousAt_cpow_const_of_re_pos (z := Z 0)
      (w := (α:ℂ)) (Or.inl (by simp [Z])) (by simpa using zero_lt_one.trans ha)).comp hz
    exact Complex.continuous_exp.continuousAt.comp (hp.div_const _)
  obtain ⟨ν,hν⟩ := exists_probabilityMeasure_of_charFun_pow_limit μ hc (fun t => by
    simp_rw [hμ]; exact stable_lattice_pow_limit (zero_lt_one.trans ha) t)
  obtain ⟨S,hS⟩ := exists_standardStableLaw_of_lattice_limit ha ha2 ν hν
  exact ⟨S,hS,fun η hη => ProbabilityMeasure.toMeasure_injective (hη.unique hS)⟩

noncomputable def standardStableLaw (α : ℝ) (ha : 1 < α) (ha2 : α < 2) : ProbabilityMeasure ℝ :=
  (exists_unique_standardStableLaw ha ha2).exists.choose

theorem isStandardStableLaw_standardStableLaw {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    IsStandardStableLaw α (standardStableLaw α ha ha2 : Measure ℝ) :=
  (exists_unique_standardStableLaw ha ha2).exists.choose_spec

/-- The constructed law has a finite first absolute moment, full support, and a
Borel density with a finite pointwise bound on the whole real line. -/
theorem standardStableLaw_regularity {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    let μ : Measure ℝ := standardStableLaw α ha ha2
    Integrable (fun x : ℝ => x) μ ∧ μ.IsOpenPosMeasure ∧
      ∃ (C : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f ∧ (∀ x, f x ≤ C) ∧ volume.withDensity f = μ := by
  let μ : Measure ℝ := standardStableLaw α ha ha2
  let : IsProbabilityMeasure μ := (standardStableLaw α ha ha2).prop
  have h : IsStandardStableLaw α μ := isStandardStableLaw_standardStableLaw ha ha2
  obtain ⟨C,hC⟩ := exists_bounded_density_of_standardStableLaw h (zero_lt_one.trans ha)
  refine ⟨integrable_id_of_standardStableLaw h ha, isOpenPosMeasure_of_standardStableLaw h ha, C,
    fun x => min (μ.rnDeriv volume x) (C:ℝ≥0∞),
    (μ.measurable_rnDeriv volume).min measurable_const, fun _ => min_le_right _ _, ?_⟩
  have hbound : μ.rnDeriv volume ≤ᵐ[volume] (fun _ => (C:ℝ≥0∞)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume)
    intro A hA _
    exact (μ.setLIntegral_rnDeriv_le (ν := volume) A).trans (by simpa using hC A)
  have he := withDensity_congr_ae (μ := (volume : Measure ℝ)) (hbound.mono
    (fun x hx => min_eq_left hx))
  exact he.trans (μ.withDensity_rnDeriv_eq volume (hC.absolutelyContinuous.trans Measure.smul_absolutelyContinuous))

/-- Formula (4.22) with the actual stable law and clock at each time before the terminal time. -/
theorem standardStable_generator_identity {d : ℕ} (hd : 1 ≤ d) {α R t s : ℝ}
    (ha : 1 < α) (ha2 : α < 2) (hR : SectionFour.windowClockRadius d α t ≤ R)
    (hs : 0 ≤ s) (hst : s < t) (x : ℝ) :
    let σ := SectionFour.windowClockScale d α (stableNormalization α) R t s
    let μ : Measure ℝ := standardStableLaw α ha ha2
    oneSidedGenerator α (smoothedAbs μ σ) x = 2/(α-1) * ∫ y, absoluteGeneratorWeight α (x+σ*y) ∂μ := by
  have hc := stableNormalization_pos ha ha2
  have ht : 0 < t-s := sub_pos.mpr hst
  have hlo := (SectionFour.windowClockScale_bounds hd ha.le hc hR hs hst.le).1
  exact SectionFour.stable_generator_identity (isStandardStableLaw_standardStableLaw ha ha2)
    ha ha2 (lt_of_lt_of_le (by positivity) hlo) x

/-- Equation (4.23) for the constructed stable law and the actual normalized clock. -/
theorem standardStable_generator_uniform_positive {d : ℕ} (hd : 1 ≤ d) {α K t : ℝ}
    (ha : 1 < α) (ha2 : α < 2) (hK : 0 < K) (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧ ∀ R ≥ SectionFour.windowClockRadius d α t, ∀ s ∈ Icc (t/2) (3*t/4), ∀ x,
      |x| ≤ K → k ≤ oneSidedGenerator α (smoothedAbs (standardStableLaw α ha ha2)
        (SectionFour.windowClockScale d α (stableNormalization α) R t s)) x :=
  SectionFour.stable_generator_uniform_positive hd (isStandardStableLaw_standardStableLaw ha ha2)
    ha ha2 hK ht

end StablePAM
