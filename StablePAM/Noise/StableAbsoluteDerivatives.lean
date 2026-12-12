import StablePAM.Noise.StableAbsoluteSymbol

/-! Differentiating the Fourier representation of the stable absolute-value smoothing. -/
open MeasureTheory Filter Set
open scoped Topology
namespace StablePAM

/-- Spatial derivative of the absolute-value smoothing as an absolutely convergent integral. -/
theorem smoothedAbs_fourier_spatial {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hσ : 0 < σ) (x : ℝ) :
    IntegrableOn (fun u => (stableFourierWave μ σ u x).im/u) (Ioi 0) ∧
    HasDerivAt (fun v => absoluteFourierConstant * smoothedAbs μ σ v)
        (∫ u in Ioi 0, (stableFourierWave μ σ u x).im/u) x := by
  let W := fun v u => stableFourierWave μ σ u v
  let F := fun v u => (1-(W v u).re)/u^2
  let D := fun v u => (W v u).im/u
  let V := volume.restrict (Ioi (0:ℝ))
  let C := |x|+1+|σ| * ∫ y, |y| ∂μ
  let B := fun u : ℝ => (Ioc (0:ℝ) 1).indicator (fun _ => C) u + Real.exp (-(σ^α)*u^α)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : Integrable B V := by
    have i1 : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => C)) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
    have i2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) (zero_lt_one.trans ha) (Real.rpow_pos_of_pos hσ α)
    exact i1.integrableOn.add (by simpa [V] using i2)
  have e (v u : ℝ) (hu : 0 < u) : HasDerivAt (F · u) (D v u) v := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (stableFourierWave_spatial_derivative hμ hσ u v)).const_sub 1 |>.div_const (u^2)
    apply h.congr_deriv
    simp only [D,W,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,sub_zero,zero_sub,neg_neg]
    field_simp
  let Q := Ioo (x-1) (x+1)
  have hQ : Q ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hD : ∀ᵐ u ∂V, ∀ v ∈ Q, ‖D v u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    intro v hv
    dsimp only [D,W,B]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < u from hu)]
    by_cases h1 : u ≤ 1
    · rw [indicator_of_mem (show u ∈ Ioc 0 1 from ⟨hu,h1⟩)]
      apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
      apply (div_le_iff₀ hu).mpr
      have hv1 : |v| ≤ |x|+1 := by
        obtain ⟨l,r⟩ := hv
        exact abs_le.mpr ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩
      apply (stableFourierWave_im_bound hμ ha σ v hu.le).trans
      dsimp [C]
      rw [mul_comm _ u]
      gcongr <;> exact hu.le
    · rw [indicator_of_notMem (show u ∉ Ioc 0 1 from fun e => h1 e.2),zero_add]
      apply (div_le_self (abs_nonneg _) (by linarith)).trans
      rw [← stableFourierWave_norm hμ hσ hu.le v]
      exact Complex.abs_im_le_norm _
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V) (F := F) (F' := D) hQ
    (Eventually.of_forall fun v => (((measurable_const.sub (Complex.continuous_re.measurable.comp
      (stableFourierWave_measurable μ σ v))).div (measurable_id.pow_const 2)).aestronglyMeasurable))
    (smoothedAbs_fourier_aux hμ ha σ x).1
    (((Complex.continuous_im.measurable.comp (stableFourierWave_measurable μ σ x)).div measurable_id).aestronglyMeasurable)
    hD hB ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun u hu v _ => e v u hu)
  exact ⟨H.1,H.2.congr_of_eventuallyEq (Eventually.of_forall fun v => (smoothedAbs_fourier_aux hμ ha σ v).2)⟩


lemma standardStableExponent_measurable (α : ℝ) : Measurable (standardStableExponent α) := by
  have eqn : Real.sign = fun x : ℝ => if x < 0 then -1 else if x = 0 then 0 else 1 := by
    funext u
    rcases lt_trichotomy u 0 with h|rfl|h <;> simp [*,Real.sign_of_neg,Real.sign_of_pos] <;> grind
  unfold standardStableExponent
  rw [eqn]
  have hm : Measurable (fun x : ℝ => if x < 0 then (-1:ℝ) else if x = 0 then 0 else 1) :=
    Measurable.ite measurableSet_Iio measurable_const (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
  fun_prop

namespace SectionFour

/-- Actual time derivative of the smoothed absolute value in its Fourier form. -/
theorem smoothedAbs_fourier_time {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {α c R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (hc : 0 < c)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) (x : ℝ) :
    HasDerivAt (fun v => absoluteFourierConstant * smoothedAbs μ (windowClockScale d α c R t v) x)
      (windowClockDensity d α R t s * ∫ u in Ioi 0,
        (((c:ℂ)*standardStableExponent α u)*stableFourierWave μ (windowClockScale d α c R t s) u x).re/u^2) s := by
  let σ := windowClockScale d α c R t
  let g := windowClockDensity d α R t
  let b := (s+t)/2
  let Q := Ioo (0:ℝ) b
  have hab : s < b := by dsimp [b]; linarith [hs.2]
  have hbt : b < t := by dsimp [b]; linarith [hs.2]
  have hbσ := windowClockScale_pos hd ha.le hc hR (hs.1.trans hab).le hbt
  let T := 1+|Real.tan (Real.pi*α/2)|
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let W := fun v u => stableFourierWave μ (σ v) u x
  let E := fun u => (c:ℂ)*standardStableExponent α u
  let F := fun v u => (1-(W v u).re)/u^2
  let D := fun v u => g v*((E u*W v u).re/u^2)
  let B := fun u : ℝ => ((2:ℝ)^d*c*T)*(u^(α-2)*Real.exp (-(σ b)^α*u^α))
  let V := volume.restrict (Ioi (0:ℝ))
  have hB : Integrable B V := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < α-2) (zero_lt_one.trans ha)
    (Real.rpow_pos_of_pos hbσ α)).const_mul _
  have e (v u : ℝ) (hv : v ∈ Q) : HasDerivAt (F · u) (D v u) v := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v
      (stableFourierWave_clock_derivative hd hμ ha hc hR (show v ∈ Ioo 0 t from ⟨hv.1,hv.2.trans hbt⟩) u x)).const_sub 1 |>.div_const (u^2)
    apply h.congr_deriv
    change -((-((g v:ℝ):ℂ) * E u * W v u).re)/u^2 = g v*((E u*W v u).re/u^2)
    rw [mul_assoc,← Complex.ofReal_neg,← Complex.real_smul,Complex.smul_re,smul_eq_mul]
    ring
  have hbound : ∀ᵐ u ∂V, ∀ v ∈ Q, ‖D v u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    intro v hv
    have hvT : v ∈ Ioo 0 t := ⟨hv.1,hv.2.trans hbt⟩
    have hg := windowClockDensity_large hd ha.le hR hvT
    have hg0 : 0 ≤ g v := (by positivity : 0 ≤ (2:ℝ)^(d-1)).trans hg.1
    have hσ := windowClockScale_pos hd ha.le hc hR hv.1.le hvT.2
    have hσb : σ b ≤ σ v := windowClockScale_antitoneOn hd ha.le hc hR ⟨hv.1.le,hvT.2.le⟩ ⟨(hs.1.trans hab).le,hbt.le⟩ hv.2.le
    have hW : ‖W v u‖ ≤ Real.exp (-(σ b)^α*u^α) := by
      rw [stableFourierWave_norm hμ hσ hu.le]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right (neg_le_neg (Real.rpow_le_rpow hbσ.le hσb (zero_lt_one.trans ha).le))
        (Real.rpow_nonneg hu.le _)
    have hE : ‖E u‖ ≤ c*(T*u^α) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (standardStableExponent_norm_le α hu) hc.le
    change ‖g v*((E u*W v u).re/u^2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hg0,abs_div,abs_of_nonneg (sq_nonneg u)]
    calc
      _ ≤ (2:ℝ)^d * ((c*(T*u^α)*Real.exp (-(σ b)^α*u^α))/u^2) := by
        exact mul_le_mul hg.2 (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
          ((norm_mul _ _).le.trans (mul_le_mul hE hW (norm_nonneg _) (by positivity [Real.rpow_nonneg hu.le α])))) (sq_nonneg _)) (by positivity) (by positivity)
      _ = _ := by dsimp [B]; rw [← stableWave_power_div_sq α hu]; ring
  have hMe (v : ℝ) : Measurable (W v) := stableFourierWave_measurable ..
  have hEme : Measurable E := measurable_const.mul (standardStableExponent_measurable α)
  have hFme (v : ℝ) : Measurable (F v) := (measurable_const.sub (Complex.continuous_re.measurable.comp (hMe v))).div (measurable_id.pow_const 2)
  have hDme (v : ℝ) : Measurable (D v) := measurable_const.mul
    ((Complex.continuous_re.measurable.comp (hEme.mul (hMe v))).div (measurable_id.pow_const 2))
  have hQ : Q ∈ 𝓝 s := Ioo_mem_nhds hs.1 hab
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V) (F := F) (F' := D) hQ
    (Eventually.of_forall fun v => (hFme v).aestronglyMeasurable) (smoothedAbs_fourier_aux hμ ha (σ s) x).1
    (hDme s).aestronglyMeasurable hbound hB (ae_of_all _ fun u v hv => e v u hv)).2
  apply (H.congr_of_eventuallyEq (Eventually.of_forall fun v => (smoothedAbs_fourier_aux hμ ha (σ v) x).2)).congr_deriv
  exact integral_const_mul ..

end SectionFour
end StablePAM
