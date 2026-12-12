import StablePAM.Corollaries.RectangleStableLaw
import StablePAM.Noise.StableLawSupport

/-! Dependence for two observations of the same positive-volume noise window. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t R : ℝ}

/-- At positive time the noise on any box of positive volume is dependent on itself.
This holds for any two versions of the compensated integral on the same noise. -/
theorem not_indepFun_same_rectangle (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (l u : Fin d → ℝ) (hl : l ≤ u)
    (hvol : 0 < rectangleVolume l u) (ht : 0 < t) (hR : 0 < R) {X Y : Ω → ℝ}
    (hX : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α R t) X)
    (hY : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α R t) Y) :
    ¬ IndepFun X Y P := by
  obtain ⟨Z,hZ,hZlaw⟩ := exists_rectangleSharpIntegral hN ha ha2 l u hl hR ht.le
  intro hXY
  have hI := hXY.congr (hX.ae_unique hZ) (hY.ae_unique hZ)
  let μ := (standardStableLaw α ha ha2 : Measure ℝ)
  let c := (stableNormalization α * rectangleVolume l u * t) ^ (1/α)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos (mul_pos (stableNormalization_pos ha ha2) hvol) ht) _
  change P.map Z = μ.map (c * ·) at hZlaw
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_standardStableLaw (isStandardStableLaw_standardStableLaw ha ha2) ha
  have hneg : 0 < P (Z ⁻¹' Iio 0) := by
    rw [← Measure.map_apply hZ.measurable measurableSet_Iio, hZlaw, Measure.map_apply (by fun_prop) measurableSet_Iio]
    have he : (c * ·) ⁻¹' Iio 0 = Iio 0 := by
      ext x
      change c*x < 0 ↔ x < 0
      constructor
      · intro h
        exact lt_of_not_ge fun hx => h.not_ge (mul_nonneg hc.le hx)
      · exact mul_neg_of_pos_of_neg hc
    rw [he]
    exact isOpen_Iio.measure_pos μ Set.nonempty_Iio
  have hpos : 0 < P (Z ⁻¹' Ioi 0) := by
    rw [← Measure.map_apply hZ.measurable measurableSet_Ioi, hZlaw, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    have he : (c * ·) ⁻¹' Ioi 0 = Ioi 0 := by ext x; simpa using mul_pos_iff_of_pos_left hc
    rw [he]
    exact isOpen_Ioi.measure_pos μ Set.nonempty_Ioi
  have he := hI.measure_inter_preimage_eq_mul (Iio 0) (Ioi 0) measurableSet_Iio measurableSet_Ioi
  have hempty : Z ⁻¹' Iio 0 ∩ Z ⁻¹' Ioi 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hf
    exact (show Z ω < 0 from hf.1).not_gt (show 0 < Z ω from hf.2)
  rw [hempty, measure_empty] at he
  exact (mul_ne_zero hneg.ne' hpos.ne') he.symm

/-- Two process versions indexed by the same box cannot be independent as random paths. -/
theorem not_indepFun_same_rectangle_process (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (l u : Fin d → ℝ) (hl : l ≤ u)
    (hvol : 0 < rectangleVolume l u) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ s : ℝ≥0, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 s) (X s))
    (hY : ∀ s : ℝ≥0, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 s) (Y s)) :
    ¬ IndepFun (fun ω s => X s ω) (fun ω s => Y s ω) P := by
  intro H
  exact not_indepFun_same_rectangle hN ha ha2 l u hl hvol (by norm_num : 0 < ((1:ℝ≥0):ℝ))
    zero_lt_one (hX 1) (hY 1) (H.comp (measurable_pi_apply (1:ℝ≥0)) (measurable_pi_apply (1:ℝ≥0)))

end StablePAM.SectionFour
