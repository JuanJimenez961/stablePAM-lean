import StablePAM.Moments.MomentBound
import StablePAM.Comparison.SmoothedAbsoluteGenerator

/-! Mark integrals used in the stable comparison. -/
open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace StablePAM

theorem lintegral_levy_small_power {α p a : ℝ} (hα : 0 ≤ α) (hp : α < p) (ha : 0 < a) :
    ∫⁻ z in Ioc 0 a, ENNReal.ofReal (z^p) ∂levyMeasure α =
      ENNReal.ofReal (α/(p-α)*a^(p-α)) := by
  have e := lintegral_indicator_rpow_levyMeasure hα 1 p (measurableSet_Ioc (a := 0) (b := a))
    (show Ioc (0:ℝ) a ⊆ Ioi 0 from fun _ h => h.1)
  simp only [one_mul,mul_one,lintegral_indicator measurableSet_Ioc] at e
  rw [e]
  have hq : -1 < p-1-α := by linarith
  have hi : IntervalIntegrable (fun z : ℝ => α*z^(p-1-α)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' hq).const_mul α
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 ((ae_restrict_mem measurableSet_Ioc).mono
    fun z hz => mul_nonneg hα (Real.rpow_nonneg hz.1.le _)), ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl hq)]
  rw [show p-1-α+1=p-α by ring,Real.zero_rpow (sub_pos.mpr hp).ne',sub_zero]
  congr 1
  ring

theorem lintegral_levy_large_one {α b : ℝ} (ha : 1 < α) (hb : 0 < b) :
    ∫⁻ z in Ioi b, ENNReal.ofReal z ∂levyMeasure α = ENNReal.ofReal (α/(α-1)*b^(1-α)) := by
  simpa only [weightTop,one_mul,mul_one,massTop,lintegral_indicator measurableSet_Ioi] using
    lintegral_weightTop ha (zero_le_one (α := ℝ)) hb

theorem lintegral_mark_min {α A B : ℝ} (ha : 1 < α) (ha2 : α < 2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ z, ENNReal.ofReal z * min (ENNReal.ofReal A) (ENNReal.ofReal B * ENNReal.ofReal z)
      ∂levyMeasure α) = ENNReal.ofReal (α/((2-α)*(α-1))) * ENNReal.ofReal A ^ (2-α) *
        ENNReal.ofReal B ^ (α-1) := by
  rcases hA.eq_or_lt with rfl | hA
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.mpr ha2)]
  rcases hB.eq_or_lt with rfl | hB
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.mpr ha)]
  let u := A/B
  have hu : 0 < u := div_pos hA hB
  let F := fun z => ENNReal.ofReal z * min (ENNReal.ofReal A) (ENNReal.ofReal B * ENNReal.ofReal z)
  have low : (∫⁻ z in Ioc 0 u, F z ∂levyMeasure α) =
      ENNReal.ofReal B * ENNReal.ofReal (α/(2-α)*u^(2-α)) := by
    rw [← lintegral_levy_small_power (zero_lt_one.trans ha).le ha2 hu,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro z hz
    have hz' : B*z ≤ A := by rw [mul_comm]; exact (le_div_iff₀ hB).mp hz.2
    have he : ENNReal.ofReal B * ENNReal.ofReal z ≤ ENNReal.ofReal A := by
      rw [← ENNReal.ofReal_mul hB.le]; exact ENNReal.ofReal_le_ofReal hz'
    simp only [F,min_eq_right he,Real.rpow_two,ENNReal.ofReal_pow hz.1.le]
    ring
  have high : (∫⁻ z in Ioi u, F z ∂levyMeasure α) =
      ENNReal.ofReal A * ENNReal.ofReal (α/(α-1)*u^(1-α)) := by
    rw [← lintegral_levy_large_one ha hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hz' := (div_lt_iff₀ hB).mp (show A/B < z from hz)
    have he : ENNReal.ofReal A ≤ ENNReal.ofReal B * ENNReal.ofReal z := by
      rw [← ENNReal.ofReal_mul hB.le,mul_comm]; exact ENNReal.ofReal_le_ofReal hz'.le
    simp [F,min_eq_left he,mul_comm]
  have hpos : ∀ᵐ z ∂levyMeasure α, z ∈ Ioi (0:ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  change (∫⁻ z, F z ∂_) = _
  rw [← Measure.restrict_eq_self_of_ae_mem hpos]
  have eu : Ioc 0 u ∪ Ioi u = Ioi (0:ℝ) := by ext z; simp only [mem_union,mem_Ioc,mem_Ioi]; grind
  have hd : Disjoint (Ioc 0 u) (Ioi u) := disjoint_left.mpr fun x hx hy => (not_lt.mpr hx.2) hy
  rw [← eu,lintegral_union measurableSet_Ioi hd,low,high]
  have h1 : B*u^(2-α) = A^(2-α)*B^(α-1) := by
    dsimp [u]; rw [Real.div_rpow hA.le hB.le,div_eq_mul_inv,← Real.rpow_neg hB.le]
    rw [show -(2-α) = (α-1)-1 by ring,Real.rpow_sub hB,Real.rpow_one]; field_simp
  have h2 : A*u^(1-α) = A^(2-α)*B^(α-1) := by
    dsimp [u]; rw [Real.div_rpow hA.le hB.le,div_eq_mul_inv,← Real.rpow_neg hB.le]
    rw [show -(1-α)=α-1 by ring,show 2-α=1+(1-α) by ring,Real.rpow_add hA,Real.rpow_one]; ring
  rw [ENNReal.ofReal_rpow_of_nonneg hA.le (sub_nonneg.mpr ha2.le),
    ENNReal.ofReal_rpow_of_nonneg hB.le (sub_nonneg.mpr ha.le),
    ← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc B*(α/(2-α)*u^(2-α))+A*(α/(α-1)*u^(1-α)) =
        (α/(2-α)+α/(α-1))*(A^(2-α)*B^(α-1)) := by linear_combination α/(2-α)*h1 + α/(α-1)*h2
    _ = _ := by field_simp; ring

theorem ae_pos_levyMeasure (α : ℝ) : ∀ᵐ z ∂levyMeasure α, 0 < z :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem integrable_mark_min {α A B : ℝ} (ha : 1 < α) (ha2 : α < 2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Integrable (fun z : ℝ => z * min A (B*z)) (levyMeasure α) := by
  refine ⟨by fun_prop,?_⟩
  change (∫⁻ z, ‖z * min A (B*z)‖ₑ ∂levyMeasure α) < ⊤
  have e : (fun z : ℝ => ‖z * min A (B*z)‖ₑ) =ᵐ[levyMeasure α] fun z =>
      ENNReal.ofReal z * min (ENNReal.ofReal A) (ENNReal.ofReal B * ENNReal.ofReal z) := by
    filter_upwards [ae_pos_levyMeasure α] with z hz
    rw [Real.eNorm_eq_ofReal (mul_nonneg hz.le (le_min hA (mul_nonneg hB hz.le))),
      ENNReal.ofReal_mul hz.le,ENNReal.ofReal_min,ENNReal.ofReal_mul hB]
  rw [lintegral_congr_ae e,lintegral_mark_min ha ha2 hA hB]
  finiteness

/-- Homogeneity of the entire Lévy measure under positive dilations. -/
theorem map_mul_levyMeasure {α c : ℝ} (ha : 0 ≤ α) (hc : 0 < c) :
    (levyMeasure α).map (c * ·) = ENNReal.ofReal (c^α) • levyMeasure α := by
  let V : Measure ℝ := volume.restrict (Ioi 0)
  let D := fun z : ℝ => ENNReal.ofReal (α*z^(-1-α))
  let L := fun z : ℝ => c*z
  have hL : Measurable L := by dsimp [L]; fun_prop
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hpre : L ⁻¹' (Ioi 0) = Ioi 0 := by ext z; simp [L,hc]
  have hV : V.map L = ENNReal.ofReal c⁻¹ • V := by
    calc V.map L = (volume.map L).restrict (Ioi 0) := by rw [Measure.restrict_map hL measurableSet_Ioi,hpre]
         _ = _ := by rw [show volume.map L = _ from Real.map_volume_mul_left hc.ne',
                          Measure.restrict_smul,abs_of_pos (inv_pos.mpr hc)]
  have hden (z : ℝ) (hz : 0 < z) : D z = ENNReal.ofReal (c^(1+α)) * D (L z) := by
    dsimp only [D,L]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),Real.mul_rpow hc.le hz.le]
    congr 1
    have he : c^(1+α)*c^(-1-α) = 1 := by rw [← Real.rpow_add hc]; ring_nf; simp
    linear_combination -α*z^(-1-α)*(he)
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ y, f y ∂(V.withDensity D).map L) = ∫⁻ y, f y ∂_ • V.withDensity D
  have hfL : Measurable fun z => f (L z) := hf.comp hL
  rw [lintegral_map hf hL,lintegral_withDensity_eq_lintegral_mul _ hD hfL,
    lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ hD hf]
  have he : (∫⁻ z, D z * f (L z) ∂V) = ENNReal.ofReal (c^(1+α)) * ∫⁻ z, (D z * f z) ∂V.map L := by
    have hDf : Measurable fun z => D z * f z := hD.mul hf
    rw [lintegral_map hDf hL,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    rw [hden z hz,mul_assoc]
  change (∫⁻ z, D z * f (L z) ∂V) = ENNReal.ofReal (c^α) * ∫⁻ z, D z * f z ∂V
  rw [he,hV,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),Real.rpow_add hc, Real.rpow_one]
  field_simp

/-- Changing the jump amplitude by c multiplies the generator by cᵅ. -/
theorem integral_levy_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α c : ℝ} (ha : 0 ≤ α) (hc : 0 < c) {f : ℝ → E} (hf : StronglyMeasurable f) :
    ∫ z, f (c*z) ∂levyMeasure α = c^α • ∫ z, f z ∂levyMeasure α := by
  rw [← integral_map (φ := (c * ·)) (by fun_prop) hf.aestronglyMeasurable,
    map_mul_levyMeasure ha hc,integral_smul_measure,ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)]

noncomputable def jumpRemainder (f : ℝ → ℝ) (x u : ℝ) : ℝ :=
  f (x+u) - f x - u*deriv f x

theorem integral_jumpRemainder {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : Measurable f) (x : ℝ) : ∫ z, jumpRemainder f x (c*z) ∂levyMeasure α =
      c^α * oneSidedGenerator α f x := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [jumpRemainder,Real.zero_rpow ha.ne']
  · exact integral_levy_dilate ha.le hc (f := jumpRemainder f x)
      ((by unfold jumpRemainder; fun_prop : Measurable (jumpRemainder f x)).stronglyMeasurable)

end StablePAM
