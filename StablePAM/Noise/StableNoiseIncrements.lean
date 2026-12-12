import StablePAM.Noise.StableNoiseIndependence
import StablePAM.Windows.WindowNoiseBoundary

/-! Additivity and exact laws of increments of the compensated stable noise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

theorem IsDetStableIntegral.sub {g h : SpaceTime d → ℝ} {X Y : Ω → ℝ}
    (hX : IsDetStableIntegral N P α g X) (hY : IsDetStableIntegral N P α h Y)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hg : Measurable g) (hh : Measurable h) (hgi : Integrable g) (hhi : Integrable h) :
    IsDetStableIntegral N P α (fun q => g q-h q) (fun ω => X ω-Y ω) := by
  refine ⟨hX.measurable.sub hY.measurable,hX.integrable.sub hY.integrable,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun _ : ℝ => (0:ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds) (by simpa only [add_zero] using hX.cutoff_l1.add hY.cutoff_l1)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a hcut
  let U := fun ω => detMarkIntegral α g (Ioi a) (N ω)-X ω
  let V := fun ω => detMarkIntegral α h (Ioi a) (N ω)-Y ω
  have he : (fun ω => detMarkIntegral α (fun q => g q-h q) (Ioi a) (N ω)-(X ω-Y ω)) =ᵐ[P] U-V := by
    filter_upwards [ae_detMarkIntegral_sub hN measurableSet_Ioi hg hh
      (integrable_markAmplitude hgi (integrable_mark_above ha hcut)) (integrable_markAmplitude hhi (integrable_mark_above ha hcut))] with ω he
    simp only [Pi.sub_apply,U,V,←he]; ring
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_sub_le le_rfl

namespace SectionFour
variable (l u : Fin d → ℝ) {s t : ℝ}
noncomputable def boxIncrementAmplitude (α s t : ℝ) (q : SpaceTime d) : ℝ :=
  rectangleSharpAmplitude l u α 1 t q - rectangleSharpAmplitude l u α 1 s q

private theorem sharp_unit_eq (v : ℝ) :
    rectangleSharpAmplitude l u α 1 v = ((Ioo 0 v) ×ˢ scaledRectangle l u 1).indicator fun _ => (1:ℝ) := by
  simp only [rectangleSharpAmplitude,Real.one_rpow]

theorem boxIncrementAmplitude_indicator (hst : s ≤ t) : boxIncrementAmplitude l u α s t =
    ((Ioo 0 t \ Ioo 0 s) ×ˢ scaledRectangle l u 1).indicator (fun _ => (1:ℝ)) := by
  funext q
  simp only [boxIncrementAmplitude,sharp_unit_eq,indicator,mem_prod,Set.mem_sdiff]
  have hh : q.1 ∈ Ioo (0:ℝ) s → q.1 ∈ Ioo 0 t := fun h => ⟨h.1,h.2.trans_le hst⟩
  split_ifs <;> simp_all

theorem measurable_boxIncrementAmplitude : Measurable (boxIncrementAmplitude l u α s t) :=
  (measurable_rectangleSharpAmplitude l u).sub (measurable_rectangleSharpAmplitude l u)

private theorem unit_sharp_integrable (hl : l ≤ u) (ht : 0≤t) :
    Integrable (rectangleSharpAmplitude l u α 1 t) := by
  simpa only [Real.rpow_one] using integrable_rectangleSharp_rpow (α := α) l u hl zero_lt_one ht zero_lt_one

theorem boxIncrementAmplitude_moment (hl : l≤u) (hs : 0≤s) (hst : s≤t) {p : ℝ} (hp : 0<p) :
    Integrable (fun q => boxIncrementAmplitude l u α s t q^p) ∧
      (∫ q, boxIncrementAmplitude l u α s t q^p) = (t-s)*rectangleVolume l u := by
  let S := (Ioo 0 t \ Ioo 0 s) ×ˢ scaledRectangle l u 1
  have hm : MeasurableSet S := (measurableSet_Ioo.diff measurableSet_Ioo).prod measurableSet_Icc
  have hv : volume S = ENNReal.ofReal ((t-s)*rectangleVolume l u) := by
    change ((volume : Measure ℝ).prod volume) ((Ioo 0 t \ Ioo 0 s) ×ˢ scaledRectangle l u 1) = _
    have hsub : Ioo (0:ℝ) s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hst
    rw [Measure.prod_prod,measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet (by simp [Real.volume_Ioo]),
      Real.volume_Ioo,Real.volume_Ioo,sub_zero,sub_zero,← ENNReal.ofReal_sub t hs,
      volume_scaledRectangle l u hl zero_le_one,one_pow,one_mul,← ENNReal.ofReal_mul (sub_nonneg.mpr hst)]
  have he : (fun q => boxIncrementAmplitude l u α s t q^p) = S.indicator (fun _ => (1:ℝ)) := by
    rw [boxIncrementAmplitude_indicator l u hst]
    funext q
    by_cases h : q ∈ S
    · simp only [S] at h; simp only [S,indicator_of_mem h,Real.one_rpow]
    · simp only [S] at h; simp only [S,indicator_of_notMem h,Real.zero_rpow hp.ne']
  rw [he]
  refine ⟨(integrableOn_const (C := (1:ℝ)) (by rw [hv]; exact ENNReal.ofReal_ne_top)).integrable_indicator hm,?_⟩
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one,measureReal_def,hv,ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hst) (rectangleVolume_nonneg l u hl))]

theorem rectangle_increment_integral (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hl : l ≤ u) (hs : 0≤s) (hst : s≤t) {X Y : Ω → ℝ}
    (hX : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) X)
    (hY : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 s) Y) :
    IsDetStableIntegral N P α (boxIncrementAmplitude l u α s t) (fun ω => X ω-Y ω) :=
  hX.sub hY hN ha (measurable_rectangleSharpAmplitude l u) (measurable_rectangleSharpAmplitude l u)
    (unit_sharp_integrable l u hl (hs.trans hst)) (unit_sharp_integrable l u hl hs)

/-- The increment distribution only depends on the elapsed time. Its Lévy exponent is
the unit mark exponent multiplied by elapsed time and the volume of the box. -/
theorem rectangle_increment_law (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hl : l ≤ u) (hs : 0≤s) (hst : s≤t) {X Y : Ω → ℝ}
    (hX : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) X)
    (hY : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 s) Y) :
    P.map (fun ω => X ω-Y ω) = (standardStableLaw α ha ha2).map
      (((stableNormalization α*((t-s)*rectangleVolume l u))^(1/α))*·) := by
  let g := boxIncrementAmplitude l u α s t
  have hm := measurable_boxIncrementAmplitude (α := α) (s := s) (t := t) l u
  have h0 : ∀ q,0≤g q := by dsimp only [g]; rw [boxIncrementAmplitude_indicator l u hst]; exact fun q => indicator_nonneg (fun _ _ => zero_le_one) q
  have mom := fun (p : ℝ) (hp : 0<p) => boxIncrementAmplitude_moment (α := α) l u hl hs hst hp
  have hp : α < (α+2)/2 := by linarith
  have hp2 : (α+2)/2 < 2 := by linarith
  obtain ⟨Z,mZ,iZ,lZ,_,law⟩ := exists_detStableIntegral (isStandardStableLaw_standardStableLaw ha ha2) hN ha hp hp2 hm h0
    (by simpa only [Real.rpow_one] using (mom 1 zero_lt_one).1) (mom _ (zero_lt_one.trans ha)).1 (mom _ (zero_lt_one.trans (ha.trans hp))).1
  have hZ : IsDetStableIntegral N P α g Z := ⟨mZ,iZ,lZ⟩
  change P.map _ = (↑(standardStableLaw α ha ha2) : Measure ℝ).map _
  rw [Measure.map_congr ((rectangle_increment_integral l u hN ha hl hs hst hX hY).ae_unique hZ),law,(mom α (zero_lt_one.trans ha)).2]

end SectionFour
end StablePAM
