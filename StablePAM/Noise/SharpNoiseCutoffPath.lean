import StablePAM.Noise.PoissonGridMaximal
import StablePAM.Corollaries.RectangleStableLaw

/-! Half-closed time representatives of the cutoff sharp noise, their paths and maximal inequality. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal NNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α a b s t T : ℝ}

open Classical in
noncomputable def sharpPathWeight (l u : Fin d → ℝ) (a : ℝ) (z : WindowAtom d) : ℝ :=
  if 0 < z.1 ∧ z.2.1 ∈ scaledRectangle l u 1 then (Ioi a).indicator id z.2.2 else 0

noncomputable def sharpCutPath (l u : Fin d → ℝ) (α a s : ℝ) (n : Measure (WindowAtom d)) : ℝ :=
  markedMass (intensity d α) (sharpPathWeight l u a) (timePast d s) n

private theorem weight_meas (l u : Fin d → ℝ) : Measurable (sharpPathWeight l u a) :=
  Measurable.ite ((measurable_fst (measurableSet_Ioi (a := (0:ℝ)))).inter ((measurable_fst.comp measurable_snd) (show MeasurableSet (scaledRectangle l u 1) from measurableSet_Icc)))
    ((measurable_id.indicator measurableSet_Ioi).comp (measurable_snd.comp measurable_snd)) measurable_const

private theorem weight_nonneg (l u : Fin d → ℝ) (ha : 0 ≤ a) (z : WindowAtom d) : 0 ≤ sharpPathWeight l u a z := by
  unfold sharpPathWeight; split_ifs
  · exact indicator_nonneg (s := Ioi a) (f := id) (fun x hx => ha.trans (le_of_lt hx)) _
  · rfl

theorem measurable_sharpCutPath (l u : Fin d → ℝ) (ha : 0 ≤ a) : Measurable (sharpCutPath l u α a s) :=
  measurable_markedMass (weight_meas l u) (weight_nonneg l u ha) _ (timePast_measurable d s)

private noncomputable def clockWeight (l u : Fin d → ℝ) (α a T : ℝ) :=
  markAmplitude (rectangleSharpAmplitude l u α 1 (T+1)) (Ioi a)

private theorem finite_weight (l u : Fin d → ℝ) (hl : l ≤ u) (hα : 1<α) (ha : 0<a) (hT : 0 ≤ T) :
    Integrable (clockWeight l u α a T) (intensity d α) := integrable_markAmplitude
      (by simpa only [Real.rpow_one] using
        integrable_rectangleSharp_rpow (α := α) l u hl zero_lt_one (by linarith : 0 ≤ T+1) (p := 1) zero_lt_one) (integrable_mark_above hα ha)

private theorem path_eq_clock (l u : Fin d → ℝ) (hs : s ≤ T) (n : Measure (WindowAtom d)) :
    sharpCutPath l u α a s n = markedMass (intensity d α) (clockWeight l u α a T) (timePast d s) n := by
  have h (ν : Measure (WindowAtom d)) : (∫ z in timePast d s, sharpPathWeight l u a z ∂ν) =
      ∫ z in timePast d s, clockWeight l u α a T z ∂ν := by
    apply setIntegral_congr_fun (timePast_measurable d s)
    intro z hz
    have hzt : z.1 < T+1 := lt_of_le_of_lt ((show z.1 ≤ s from hz).trans hs) (by linarith)
    by_cases hx : 0 < z.1 ∧ z.2.1 ∈ scaledRectangle l u 1
    · simp [clockWeight,markAmplitude,rectangleSharpAmplitude,sharpPathWeight,hx,hx.1,hx.2,hzt]
    · have hnot : (z.1,z.2.1) ∉ Ioo 0 (T+1) ×ˢ scaledRectangle l u 1 := fun h => hx ⟨h.1.1,h.2⟩
      simp [clockWeight,markAmplitude,rectangleSharpAmplitude,sharpPathWeight,hx,indicator_of_notMem hnot]
  exact congrArg₂ (·-·) (h n) (h (intensity d α))

private theorem clock_weight_meas (l u : Fin d → ℝ) : Measurable (clockWeight l u α a T) :=
  measurable_markAmplitude (measurable_rectangleSharpAmplitude l u) measurableSet_Ioi

private theorem clock_weight_nonneg (l u : Fin d → ℝ) (ha : 0<a) : ∀ z, 0 ≤ clockWeight l u α a T z :=
  markAmplitude_nonneg (rectangleSharpAmplitude_nonneg l u zero_le_one) (Ioi_subset_Ioi ha.le)

theorem integrable_sharpCutPath (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    (hl : l ≤ u) (hα : 1<α) (ha : 0<a) (s : ℝ) :
    Integrable (fun ω => sharpCutPath l u α a s (N ω)) P := by
  let T := max 0 s
  simp_rw [path_eq_clock l u (le_max_right 0 s)]
  exact markedMass_integrable hN (clock_weight_meas l u) (clock_weight_nonneg l u ha)
    (finite_weight l u hl hα ha (le_max_left 0 s)) (timePast_measurable d s)

theorem ae_sharpCutPath_eq (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ) (s : ℝ) :
    ∀ᵐ ω ∂P, sharpCutPath l u α a s (N ω) = detMarkIntegral α (rectangleSharpAmplitude l u α 1 s) (Ioi a) (N ω) := by
  let G := markAmplitude (rectangleSharpAmplitude l u α 1 s) (Ioi a)
  have e (ν : Measure (WindowAtom d)) (hz : ν {z | z.1=s}=0) :
      (∫ z in timePast d s, sharpPathWeight l u a z ∂ν) = ∫ z,G z ∂ν := by
    rw [←integral_indicator (timePast_measurable d s)]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ z ∂ν,z.1 ≠ s from ae_iff.mpr (by simpa using hz)] with z ht
    by_cases hx : 0 < z.1 ∧ z.2.1 ∈ scaledRectangle l u 1
    · by_cases hs : z.1 < s
      · have h := show z ∈ timePast d s from hs.le
        simp [indicator_of_mem h,G,markAmplitude,rectangleSharpAmplitude,sharpPathWeight,hx,hx.1,hx.2,hs]
      · have h : z ∉ timePast d s := fun h => hs (lt_of_le_of_ne h ht)
        simp [indicator_of_notMem h,G,markAmplitude,rectangleSharpAmplitude,hs]
    · have h : (z.1,z.2.1) ∉ Ioo 0 s ×ˢ scaledRectangle l u 1 := fun h => hx ⟨h.1.1,h.2⟩
      by_cases hp : z ∈ timePast d s <;> simp [hp,G,markAmplitude,rectangleSharpAmplitude,sharpPathWeight,hx,indicator_of_notMem h]
  filter_upwards [ae_noise_time_slice_zero hN s] with ω hω
  exact congrArg₂ (·-·) (e _ hω) (e _ (time_slice_null ..))

theorem ae_sharpCutPath_cadlag (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    (hl : l ≤ u) (hα : 1<α) (ha : 0<a) :
    ∀ᵐ ω ∂P, IsCadlag fun s => sharpCutPath l u α a s (N ω) := by
  have hh (n : ℕ) := ae_markedMass_cadlag hN (clock_weight_meas l u) (finite_weight l u hl hα ha (Nat.cast_nonneg n))
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  constructor
  · apply isRightContinuous_iff_continuousWithinAt_Ici.mpr
    intro s
    obtain ⟨n,hn⟩ := exists_nat_gt s
    apply ((isRightContinuous_iff_continuousWithinAt_Ici.mp (hω n).1) s).congr_of_eventuallyEq _ (path_eq_clock l u hn.le _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with r hr
    exact path_eq_clock l u (le_of_lt hr) _
  · intro s
    obtain ⟨n,hn⟩ := exists_nat_gt s
    obtain ⟨x,hx⟩ := (hω n).2 s
    refine ⟨x,hx.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with r hr
    exact (path_eq_clock l u (le_of_lt hr) _).symm

/-- Weak maximal inequality for the difference of two cutoff paths on a countable time grid. -/
theorem sharpCutPath_grid_maximal (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    (hl : l ≤ u) (hα : 1<α) (ha : 0<a) (hb : 0<b) (hT : 0 ≤ T)
    (q : ℕ → ℝ) (hq : ∀ n, q n ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞)*P {ω | ∃ n,(ε:ℝ) ≤ |sharpCutPath l u α a (q n) (N ω)-sharpCutPath l u α b (q n) (N ω)|} ≤
      ENNReal.ofReal (∫ ω, |sharpCutPath l u α a T (N ω)-sharpCutPath l u α b T (N ω)| ∂P) := by
  have H (a) (ha : 0<a) := markedMass_martingale hN (clock_weight_meas l u) (clock_weight_nonneg l u ha) (finite_weight l u hl hα ha hT)
  have ht := countable_grid_maximal ((H a ha).sub (H b hb)) q hq ε
  simpa only [Pi.sub_apply,←path_eq_clock l u (hq _),←path_eq_clock l u (le_refl T)] using ht

end StablePAM.SectionFour
