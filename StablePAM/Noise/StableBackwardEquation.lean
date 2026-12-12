import StablePAM.Noise.StableJumpDensity
import StablePAM.Noise.StableAbsoluteBackward
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The backward time-changed stable generator equation for every Lipschitz observable. -/
open MeasureTheory Set Filter
open scoped Topology
namespace StablePAM

private lemma integrable_mul_deriv_lipschitz {T : ℝ → ℝ} (hT : Integrable T) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (σ x : ℝ) : Integrable (fun y => T y*deriv f (x+σ*y)) := by
  apply hT.norm.mono' (hT.aestronglyMeasurable.mul (((measurable_deriv f).comp (by fun_prop)).aestronglyMeasurable))
  apply ae_of_all
  intro y
  change |T y*deriv f (x+σ*y)| ≤ |T y|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_deriv_le_of_lipschitz hf)

/-- Translates of the slope of the absolute value determine an integrable signed density.
Subtracting two such translates tests an interval, then Lebesgue differentiation identifies
the density at almost every point. -/
private lemma ae_zero_of_deriv_abs_translates {T : ℝ → ℝ} (hT : Integrable T) {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ x : ℝ, (∫ y : ℝ, T y*deriv (abs : ℝ → ℝ) (x+σ*y))=0) : ∀ᵐ y, T y=0 := by
  let hLip : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
  have H {a b : ℝ} (hab : a < b) : (∫ y in Ioc a b, T y) = 0 := by
    let F := fun a y : ℝ => T y * deriv (abs : ℝ → ℝ) (-(σ*a)+σ*y)
    have hi (a : ℝ) : Integrable (F a) := integrable_mul_deriv_lipschitz hT hLip σ _
    have en : (∫ y, F a y - F b y) = 0 := by rw [integral_sub (hi a) (hi b),show (∫ y, F a y)=0 from h _,show (∫ y, F b y)=0 from h _,sub_zero]
    have E : (fun y => F a y-F b y) =ᵐ[volume] (Ioc a b).indicator (fun y => 2*T y) := by
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) a,Measure.ae_ne (volume : Measure ℝ) b] with y hya hyb
      dsimp only [F]
      rcases lt_or_gt_of_ne hya with l|l
      · have l1 : -(σ*a)+σ*y<0 := by nlinarith [mul_lt_mul_of_pos_left l hσ]
        have l2 : -(σ*b)+σ*y<0 := by nlinarith [mul_lt_mul_of_pos_left (l.trans hab) hσ]
        rw [deriv_abs_neg l1,deriv_abs_neg l2,indicator_of_notMem (show y ∉ Ioc a b from fun e => e.1.not_gt l)]
        ring
      · have l1 : 0 < -(σ*a)+σ*y := by nlinarith [mul_lt_mul_of_pos_left l hσ]
        rcases lt_or_gt_of_ne hyb with k|k
        · rw [deriv_abs_pos l1,deriv_abs_neg (by nlinarith [mul_lt_mul_of_pos_left k hσ] : -(σ*b)+σ*y<0),
            indicator_of_mem (show y ∈ Ioc a b from ⟨l,k.le⟩)]
          ring
        · rw [deriv_abs_pos l1,deriv_abs_pos (by nlinarith [mul_lt_mul_of_pos_left k hσ] : 0 < -(σ*b)+σ*y),
            indicator_of_notMem (show y ∉ Ioc a b from fun e => k.not_ge e.2)]
          ring
    rw [integral_congr_ae E,integral_indicator measurableSet_Ioc,integral_const_mul] at en
    linarith
  have Q (x : ℝ) : (∫ y in 0..x, T y) = 0 := by
    rcases lt_trichotomy 0 x with hx|hx|hx
    · rw [intervalIntegral.integral_of_le hx.le,H hx]
    · simp [hx]
    · rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hx.le,H hx,neg_zero]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hT.locallyIntegrable] with y hy
  have H' := hy 0
  simp only [Q] at H'
  exact H'.unique (hasDerivAt_const y 0)

namespace SectionFour

/-- On the actual stable window clock, the generator kernel equals a multiple of the
size-weighted stable density. This identity is derived using the nonsmooth absolute-value test. -/
theorem stableJumpDerivativeDensity_on_window {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {α R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) :
    let σ := windowClockScale d α (stableNormalization α) R t s
    ∀ᵐ y, stableJumpDerivativeDensity μ α σ y =
      ((stableNormalization α)/α * σ^(1-α)) * (stableDensity μ y*y) := by
  let c := stableNormalization α
  let σ := windowClockScale d α c R t s
  let g := windowClockDensity d α R t s
  let B := c/α*σ^(1-α)
  let K := stableJumpDerivativeDensity μ α σ
  let T := fun y => K y - B*(stableDensity μ y*y)
  have hc : 0 < c := stableNormalization_pos ha ha2
  have hσ : 0 < σ := windowClockScale_pos hd ha.le hc hR hs.1.le hs.2
  have hg : 0 < g := lt_of_lt_of_le (by positivity) (windowClockDensity_large hd ha.le hR hs).1
  have hk : Integrable K := integrable_stableJumpDerivativeDensity hμ ha ha2 hσ
  have hp : Integrable (fun y => stableDensity μ y*y) := stableDensity_integrable_mul hμ ha (integrable_id_of_standardStableLaw hμ ha)
  have hbp : Integrable (fun y => B*(stableDensity μ y*y)) := hp.const_mul B
  have ht : Integrable T := hk.sub hbp
  have hLip : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
  have H (x : ℝ) : (∫ y, T y*deriv (abs : ℝ → ℝ) (x+σ*y)) = 0 := by
    let F := fun y => deriv (abs : ℝ → ℝ) (x+σ*y)
    let G := oneSidedGenerator α (smoothedAbs μ σ) x
    have h1 := stableSmooth_windowClock_hasDerivAt hd hμ ha hc hR hs hLip x
    have h2 := smoothedAbs_backward_generator hd hμ ha ha2 hR hs x
    have e : (∫ y, F y*y ∂μ)*(-g*B) = -g*G := by
      have e := h1.unique h2
      convert e using 1
      change (∫ y, F y*y ∂μ)*(-g*B) = _ * (-(c/α)*g*σ^(1-α))
      dsimp only [B,F]; ring
    have eg : G = B*∫ y, F y*y ∂μ := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hg.ne')
      change -g*G = -g*(B*_)
      rw [← e]; ring
    have ek : G = ∫ y, K y*F y := oneSidedGenerator_eq_stableJumpDerivativeDensity hμ ha ha2 hσ hLip x
    rw [integral_stableDensity hμ ha] at eg
    have hi1 := integrable_mul_deriv_lipschitz hk hLip σ x
    have hi2 := integrable_mul_deriv_lipschitz hbp hLip σ x
    calc
      _ = (∫ y, K y*F y) - (∫ y, B*(stableDensity μ y*y)*F y) := by
        rw [← integral_sub hi1 hi2]
        apply integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [T,F]; ring
      _ = G - B*(∫ y, stableDensity μ y*(F y*y)) := by
        rw [← ek,← integral_const_mul]
        congr 1
        apply integral_congr_ae (ae_of_all _ fun y => ?_)
        ring
      _ = 0 := sub_eq_zero.mpr eg
  filter_upwards [ae_zero_of_deriv_abs_translates ht hσ H] with y hy
  exact sub_eq_zero.mp hy

/-- The backward equation in Lemma 4.1 for every 1-Lipschitz function, including arbitrary nonsmooth tests. -/
theorem stableSmooth_backward_generator {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {α R t s : ℝ} (hμ : IsStandardStableLaw α μ) (ha : 1 < α) (ha2 : α < 2)
    (hR : windowClockRadius d α t ≤ R) (hs : s ∈ Ioo 0 t) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    HasDerivAt (fun v => stableSmooth μ f (windowClockScale d α (stableNormalization α) R t v) x)
      (-windowClockDensity d α R t s *
        oneSidedGenerator α (stableSmooth μ f (windowClockScale d α (stableNormalization α) R t s)) x) s := by
  let c := stableNormalization α
  let σ := windowClockScale d α c R t s
  let g := windowClockDensity d α R t s
  let F := fun y => deriv f (x+σ*y)
  have hc : 0 < c := stableNormalization_pos ha ha2
  have hσ : 0 < σ := windowClockScale_pos hd ha.le hc hR hs.1.le hs.2
  have eqn : oneSidedGenerator α (stableSmooth μ f σ) x = (c/α * σ^(1-α)) * ∫ y, F y*y ∂μ := by
    rw [oneSidedGenerator_eq_stableJumpDerivativeDensity hμ ha ha2 hσ hf,integral_stableDensity hμ ha,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [stableJumpDerivativeDensity_on_window hd hμ ha ha2 hR hs] with y hy
    rw [hy]
    dsimp [F]; ring
  apply (stableSmooth_windowClock_hasDerivAt hd hμ ha hc hR hs hf x).congr_deriv
  change (∫ y, F y*y ∂μ)*(-(c/α)*g*σ^(1-α)) = -g*oneSidedGenerator α (stableSmooth μ f σ) x
  rw [eqn]; ring

end SectionFour
end StablePAM
