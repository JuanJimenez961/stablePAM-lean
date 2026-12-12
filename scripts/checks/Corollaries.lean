import StablePAM.Main.RectangleLevyProcess
import StablePAM.Corollaries.RectangleOverlapControl
import StablePAM.Noise.StableNoiseIndependence
import StablePAM.Main.SpatialLawOfLargeNumbers

/-! Run with `lake env lean scripts/checks/Corollaries.lean` in the project. -/
open Filter Set MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour
open scoped Topology ENNReal NNReal
namespace CorollaryReview

/-- Choose the processes for a family of boxes first. Test any finite selection
at arbitrary nonnegative times, with repeated indices and any admissible common coupling. -/
theorem common_processes {d : ℕ} {J Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N]
    {α : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d) (ha : 1 < α)
    (ha2 : α < 2) (hs : (d : ℝ) * (α-1)/2 < 1)
    (l u : J → Fin d → ℝ) (hl : ∀ j, l j ≤ u j) :
    ∃ Z : J → ℝ → Ω → ℝ,
      (∀ j ω, IsCadlag (fun t => Z j t ω)) ∧
      (∀ j (t : ℝ≥0), IsDetStableIntegral N P α
        (((Ioo 0 (t : ℝ)) ×ˢ (Icc (l j) (u j))).indicator (fun _ => 1)) (Z j t)) ∧
      ((∀ i j, i ≠ j → volume (Icc (l i) (u i) ∩ Icc (l j) (u j)) = 0) →
       iIndepFun (fun j ω (t : ℝ≥0) => Z j t ω) P) ∧
      ∀ (k : ℕ) (j : Fin k → J) (t : Fin k → ℝ≥0) (β : ℝ → ℝ),
        (∀ᶠ R in atTop, 0 < β R) →
        Tendsto (fun R => (β R)^α * Real.log R) atTop (𝓝 0) →
        TendstoInDistribution (fun R ω i => R^(-(d : ℝ)/α) / β R *
          ∫ x in Icc (fun h => R * l (j i) h) (fun h => R * u (j i) h),
            uStar α (β R) (N ω) (t i, x) - 1)
          atTop (fun ω i => Z (j i) (t i) ω) (fun _ => P) P := by
  choose Z _ hcad hI _ using
    fun j => exists_rectangle_levy_process hN ha ha2 (l j) (u j) (hl j)
  refine ⟨Z, hcad, ?_, ?_, ?_⟩
  · intro j t
    simpa [rectangleSharpAmplitude, scaledRectangle] using hI j t
  · intro hnull
    apply rectangle_stable_process_independent hN l u _ hI
    simpa [scaledRectangle] using hnull
  · intro k j t β hb hrate
    exact rectangle_finite_dimensional_convergence hN hd ha ha2 hs
      (fun i => l (j i)) (fun i => u (j i)) (fun i => hl (j i))
      (fun i => (t i : ℝ)) (fun i => (t i).property) tendsto_id hb hrate
      (fun i => hI (j i) (t i))

/-- The rate controls the actual supremum of expectations for positive couplings. -/
theorem supremum_rate {d : ℕ} {α q t : ℝ} (ha : 1 < α) (ha2 : α < 2)
    (hs : (d : ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hq : 1 < q) (hqa : q < α) :
    ∃ C ≥ (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ R ≥ Real.exp 1,
      sSup ((fun β => ∫ ω, |spatialMean α β R t (N ω) - 1| ∂P) '' Ioc 0 1) ≤
        C * R^(-((d : ℝ)*(1-1/q))) * (Real.log R)^(((d : ℝ)*(1-1/q))/2) := by
  obtain ⟨C, hC, H⟩ := spatialMean_L1_rate ha ha2 hs ht hq hqa
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ N _ hN R hR
  apply csSup_le
  · exact ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact H hN hβ.1.le hβ.2 R hR

#print axioms CorollaryReview.common_processes
#print axioms CorollaryReview.supremum_rate
end CorollaryReview
