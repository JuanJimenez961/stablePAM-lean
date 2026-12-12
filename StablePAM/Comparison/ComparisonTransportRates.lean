import StablePAM.Comparison.ComparisonConvex
import StablePAM.Comparison.WindowComparisonUniform
import StablePAM.Comparison.ComparisonCutoffRates
import StablePAM.Moments.SpatialCutoffMoment

/-! The two-sided Wasserstein rate for the law of the normalized full spatial average. -/
open MeasureTheory ProbabilityTheory Set ENNReal
namespace StablePAM.SectionFour

set_option maxHeartbeats 1000000 in
theorem window_moment_rates_of_bounds_bounded {Λ : ℝ} {d : ℕ} {α t K : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hB : ∀ R ≥ windowClockRadius d α t, ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      WindowComparisonBounds d α R t (standardStableLaw α hα hα2) f K) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → comparisonRate α β R ≤ Λ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    let D := wassersteinOne (fullWindowLaw N P α β R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
    c*comparisonRate α β R-C*R^(-(1:ℝ)/2) ≤
      (∫ x, |x| ∂fullWindowLaw N P α β R t) - ∫ x, |x| ∂sharpBoxLaw d α t (standardStableLaw α hα hα2) ∧
    D ≤ ENNReal.ofReal (C*(comparisonRate α β R+R⁻¹)) := by
  let μ : Measure ℝ := standardStableLaw α hα hα2
  have hμ : IsStandardStableLaw α μ := isStandardStableLaw_standardStableLaw hα hα2
  obtain ⟨γ,p,p',hγ,_,hp,hpp,hp'2,hgap,_⟩ := exists_spatial_moment_exponents hα hα2 hda
  have hp2 := hpp.trans hp'2
  have hpd : (d:ℝ)*(p-1)/2<1 := by linarith only [hgap,mul_nonneg hγ (sub_nonneg.mpr hp.le)]
  let L := (α*comparisonCutoffExponent d α)*Λ
  have hfac : 0 ≤ α*comparisonCutoffExponent d α := mul_nonneg (zero_lt_one.trans hα).le (comparisonCutoffExponent_pos hα).le
  have hL : 0 ≤ L := mul_nonneg hfac hΛ
  obtain ⟨C₁,C₂,h₁,h₂,H⟩ := comparison_test_rates_bounded hd hμ hα hp hp2 hpd ht hK hL
  obtain ⟨R₁,c₃,hR₁,hc₃,Hlow⟩ := comparisonT1_lower_bounded hd hα hp hp2 hpd ht hL
  let D := comparisonTailCost d α t + stableBoundaryCost d α t μ
  have hD : 0 ≤ D := add_nonneg (comparisonTailCost_nonneg d hα ht.le) (stableBoundaryCost_nonneg hα hα2 ht.le)
  let U := C₁*(1+comparisonCutoffExponent d α)+C₂
  have hU : 0 ≤ U := by dsimp [U]; positivity [comparisonCutoffExponent_pos (d := d) hα]
  let C := 1+U+5*C₂+D+4*c₃
  have hC : 0 < C := by dsimp [C]; positivity
  let R₀ := max (max (Real.exp 1) (windowClockRadius d α t)) (max R₁ (Real.exp (2*C₂/c₃)))
  refine ⟨c₃/2,C,R₀,by positivity,hC,(le_max_left ..).trans (le_max_left ..),?_⟩
  intro β R hβ hβ1 hR hbgt Ω _ P _ N _ hN
  have he : Real.exp 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hr : 0 < R := (Real.exp_pos _).trans_le he
  have hrs : 1 ≤ R := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans he
  have hclock : windowClockRadius d α t ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hr₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have habsorb : 2*C₂/c₃ ≤ Real.log R :=
    (Real.le_log_iff_exp_le hr).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  let b := comparisonCutoff d α R
  have hb : 1 ≤ b := comparisonCutoff_ge_one hα hrs
  have hlog : α*β^α*Real.log b ≤ L := by
    rw [comparisonCutoff_mark_moment hr]
    exact mul_le_mul_of_nonneg_left hbgt hfac
  let rate := comparisonRate α β R
  have hβpow := Real.rpow_nonneg hβ.le α
  have hrate : 0 ≤ rate := mul_nonneg hβpow (Real.log_nonneg hrs)
  have hInv := inv_nonneg.mpr hr.le
  have hbpow : β^α ≤ rate := by
    simpa only [rate,comparisonRate,mul_one] using mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le hr).mpr he) hβpow
  have hi := integrable_fullWindowLaw_id (R := R) hN hα hα2 hda hβ.le ht.le
  have hj := integrable_sharpBoxLaw_id (d := d) (α := α) (t := t) (integrable_id_of_standardStableLaw hμ hα)
  have Hf (f : ℝ → ℝ) (hf : LipschitzWith 1 f) := H hβ hβ1 hb hlog hclock hN f hf (hB R hclock f hf)
  have htail : (R^((d:ℝ)/α)/b)^(α-1) = R⁻¹ := comparisonCutoff_tail hα hr
  have hf : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  constructor
  · rcases le_total (R^(-(3/(4*α)))) β with branch | branch
    · have hlow := (Hf abs hf).2 (c₃*rate) (fun a ha ha1 => Hlow hr₁ hβ hβ1 ha ha1 (b := b) rfl branch hlog hN)
      rw [htail] at hlow
      have hcross := mul_le_mul_of_nonneg_left (cross_le_of_large_branch hd hα hrs branch) h₂
      have hcomp : C₂*β^α ≤ (c₃/2)*rate := by
        have hh := (div_le_iff₀ hc₃).mp habsorb
        dsimp only [rate,comparisonRate]
        linarith only [mul_le_mul_of_nonneg_left hh hβpow]
      have hinvhalf : R⁻¹ ≤ R^(-(1:ℝ)/2) := by
        rw [← Real.rpow_neg_one]
        apply Real.rpow_le_rpow_of_exponent_le hrs; norm_num
      have hDC : D ≤ C := by dsimp [C]; linarith
      have hsp := mul_le_mul hDC hinvhalf hInv hC.le
      change c₃/2*rate-C*R^(-(1:ℝ)/2) ≤ _
      dsimp only [D] at hsp
      linarith only [hlow,hcross,hcomp,hsp]
    · have hsmall := rate_le_of_small_branch hα hβ.le hr hrs branch
      have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ c₃/2 by positivity)
      have hnon (a : ℝ) : 0 ≤ comparisonT1 N P α β a b R t (windowStableGenerator d α R t μ abs) := by
        apply comparisonT1_nonneg hα.le
        intro s hs x
        change 0 ≤ oneSidedGenerator α (smoothedAbs (standardStableLaw α hα hα2) _) x
        rw [standardStable_generator_identity hd hα hα2 hclock hs.1.le hs.2]
        exact absoluteWindowTest_nonneg hα _ _ _
      have hlow := (Hf abs hf).2 0 (fun a _ _ => hnon a)
      rw [htail] at hlow
      have hhalf : R⁻¹ ≤ R^(-(1:ℝ)/2) := by
        rw [← Real.rpow_neg_one]; apply Real.rpow_le_rpow_of_exponent_le hrs; norm_num
      have hpowsmall := hbpow.trans hsmall
      have hcross := (cross_le_critical_add_inverse hd hα hβ.le hrs).trans (add_le_add hpowsmall hhalf)
      have hsp := mul_le_mul_of_nonneg_left hhalf hD
      have hcoef : 4*(c₃/2)+5*C₂+D ≤ C := by dsimp [C]; linarith
      have hmain := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le (-(1:ℝ)/2))
      change c₃/2*rate-C*R^(-(1:ℝ)/2) ≤ _
      dsimp only [D] at hmain hsp
      linarith only [hmul,hlow,mul_le_mul_of_nonneg_left hcross h₂,hsp,hmain]
  · apply wassersteinOne_le_of_lipschitz hi hj
    intro f hf
    have Hu := (Hf f hf).1
    rw [htail] at Hu
    have hcrit := mul_le_mul_of_nonneg_left (comparisonCutoff_critical_rate (d := d) hα hβ.le he) h₁
    have hcross := mul_le_mul_of_nonneg_left (cross_le_critical_add_inverse hd hα hβ.le hrs) h₂
    have hcross' := mul_le_mul_of_nonneg_left hbpow h₂
    have hUC : U ≤ C := by dsimp [C]; linarith
    have hIC : C₂+D ≤ C := by dsimp [C]; linarith
    have h1 := mul_le_mul_of_nonneg_right hUC hrate
    have h2 := mul_le_mul_of_nonneg_right hIC hInv
    dsimp only [U,D,rate] at h1 h2 hcross'
    dsimp only [b] at Hu
    linarith only [Hu,hcrit,hcross,hcross',h1,h2]

/-- Specialization to the manuscript’s small-budget range. -/
theorem window_moment_rates_of_bounds {d : ℕ} {α t K : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K)
    (hB : ∀ R ≥ windowClockRadius d α t, ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      WindowComparisonBounds d α R t (standardStableLaw α hα hα2) f K) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → comparisonRate α β R ≤ comparisonBudget d α →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    let D := wassersteinOne (fullWindowLaw N P α β R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
    c*comparisonRate α β R-C*R^(-(1:ℝ)/2) ≤
      (∫ x, |x| ∂fullWindowLaw N P α β R t) - ∫ x, |x| ∂sharpBoxLaw d α t (standardStableLaw α hα hα2) ∧
    D ≤ ENNReal.ofReal (C*(comparisonRate α β R+R⁻¹)) :=
  window_moment_rates_of_bounds_bounded hd hα hα2 hda ht (comparisonBudget_pos hα).le hK hB

/-- Signed lower bound on the difference of the two absolute first moments, with explicitly
calibrated budget independent of terminal time. -/
theorem window_absMoment_and_wasserstein_bounded {Λ : ℝ} {d : ℕ} {α t : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hΛ : 0 ≤ Λ) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → comparisonRate α β R ≤ Λ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    let D := wassersteinOne (fullWindowLaw N P α β R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
    c*comparisonRate α β R-C*R^(-(1:ℝ)/2) ≤
      (∫ x, |x| ∂fullWindowLaw N P α β R t) - ∫ x, |x| ∂sharpBoxLaw d α t (standardStableLaw α hα hα2) ∧
    D ≤ ENNReal.ofReal (C*(comparisonRate α β R+R⁻¹)) := by
  obtain ⟨K,hK,H⟩ := windowComparisonBounds_uniform hd (isStandardStableLaw_standardStableLaw hα hα2) hα hα2
  exact window_moment_rates_of_bounds_bounded hd hα hα2 hda ht hΛ hK (fun _ hR _ hf => H hR hf)

/-- Specialization to the manuscript’s small-budget range. -/
theorem window_absMoment_and_wasserstein {d : ℕ} {α t : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → comparisonRate α β R ≤ comparisonBudget d α →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    let D := wassersteinOne (fullWindowLaw N P α β R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
    c*comparisonRate α β R-C*R^(-(1:ℝ)/2) ≤
      (∫ x, |x| ∂fullWindowLaw N P α β R t) - ∫ x, |x| ∂sharpBoxLaw d α t (standardStableLaw α hα hα2) ∧
    D ≤ ENNReal.ofReal (C*(comparisonRate α β R+R⁻¹)) :=
  window_absMoment_and_wasserstein_bounded hd hα hα2 hda ht (comparisonBudget_pos hα).le

/-- Two-sided Wasserstein estimate for the full normalized solution at a fixed budget cap `Λ`.
The constants `c`, `C` and the radius threshold `R₀` may depend on `d`, `α`, `t` and `Λ`. -/
theorem window_two_sided_wasserstein_bounded {Λ : ℝ} {d : ℕ} {α t : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) (hΛ : 0 ≤ Λ) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → comparisonRate α β R ≤ Λ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    let D := wassersteinOne (fullWindowLaw N P α β R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
    ENNReal.ofReal (c*comparisonRate α β R-C*R^(-(1:ℝ)/2)) ≤ D ∧
    D ≤ ENNReal.ofReal (C*(comparisonRate α β R+R⁻¹)) := by
  obtain ⟨c,C,R₀,hc,hC,hR₀,H⟩ := window_absMoment_and_wasserstein_bounded hd hα hα2 hda ht hΛ
  refine ⟨c,C,R₀,hc,hC,hR₀,?_⟩
  intro β R hβ hβ1 hR hb Ω _ P _ N _ hN
  have rates := H hβ hβ1 hR hb hN
  have hi := integrable_fullWindowLaw_id (R := R) hN hα hα2 hda hβ.le ht.le
  have hj := integrable_sharpBoxLaw_id (d := d) (α := α) (t := t) (integrable_id_of_standardStableLaw
    (isStandardStableLaw_standardStableLaw hα hα2) hα)
  have hf : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul; intro x y; simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  exact ⟨(ENNReal.ofReal_le_ofReal (rates.1.trans (le_abs_self _))).trans
    (lipschitz_integral_le_wassersteinOne hf (integrable_lipschitz_one hi hf) (integrable_lipschitz_one hj hf)),rates.2⟩

/-- In the manuscript’s small-budget range, the constants `c`, `C`, the budget cap `c₀`
and the radius threshold `R₀` depend only on `d`, `α` and `t`. -/
theorem window_two_sided_wasserstein {d : ℕ} {α t : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0 < t) :
    ∃ c C c₀ R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0 < β → β ≤ 1 → R₀ ≤ R → comparisonRate α β R ≤ c₀ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    let D := wassersteinOne (fullWindowLaw N P α β R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
    ENNReal.ofReal (c*comparisonRate α β R-C*R^(-(1:ℝ)/2)) ≤ D ∧
    D ≤ ENNReal.ofReal (C*(comparisonRate α β R+R⁻¹)) := by
  obtain ⟨c,C,R₀,hc,hC,hR,H⟩ := window_two_sided_wasserstein_bounded hd hα hα2 hda ht (comparisonBudget_pos hα).le
  exact ⟨c,C,comparisonBudget d α,R₀,hc,hC,comparisonBudget_pos hα,hR,H⟩

end StablePAM.SectionFour
