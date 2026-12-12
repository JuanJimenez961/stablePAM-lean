import StablePAM.Noise.StableDensityTranslation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Spatial smoothness of stable averaging of an arbitrary Lipschitz observable. -/
open MeasureTheory
open scoped ContDiff
namespace StablePAM

private lemma unit_lipschitz_factor {f : ℝ → ℝ} {k : NNReal} (h : LipschitzWith k f) :
    ∃ C : ℝ, 0 < C ∧ ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ ∀ x, f x = C*g x := by
  let C := (k:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun x => f x/C,?_,fun x => by field_simp⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hC]
  apply (div_le_iff₀ hC).mpr
  have e := h.dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq] at e
  apply e.trans
  dsimp [C]
  nlinarith [abs_nonneg (x-y)]

private lemma half_stable_scale {σ α : ℝ} (hσ : 0 < σ) (ha : 0 < α) :
    ∃ b : ℝ, 0 < b ∧ b^α+b^α=σ^α := by
  let b := (σ^α/2)^(1/α)
  have h : 0 < σ^α/2 := by positivity
  have hb : b^α = σ^α/2 := by
    unfold b
    rw [← Real.rpow_mul h.le,one_div_mul_cancel ha.ne',Real.rpow_one]
  exact ⟨b,Real.rpow_pos_of_pos h _,by rw [hb]; ring⟩

/-- The actual stable law maps every Lipschitz input to a spatially C∞ function at every
positive scale. Each induction step splits the stable semigroup into two equal increments. -/
theorem stableSmooth_contDiff {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hσ : 0 < σ) : ContDiff ℝ ∞ (stableSmooth μ f σ) := by
  have H : ∀ n : ℕ, ∀ {r : ℝ}, 0 < r → ∀ {f : ℝ → ℝ}, LipschitzWith 1 f → ContDiff ℝ n (stableSmooth μ f r) := by
    intro n
    induction n with
    | zero => intro r hr f h; exact contDiff_zero.mpr (stableSmooth_lipschitz hμ ha h r).continuous
    | succ n ih =>
      intro r hr f h
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun x => (stableSmooth_space_derivative hμ ha h hr x).differentiableAt,by simp,?_⟩
      obtain ⟨b,hb,hsum⟩ := half_stable_scale hr (zero_lt_one.trans ha)
      let P := stableSmooth μ f b
      have hP : LipschitzWith 1 P := stableSmooth_lipschitz hμ ha h b
      have hD := stableSmooth_gradient_lipschitz hμ ha h hb
      obtain ⟨C,hC,g,hg,hfg⟩ := unit_lipschitz_factor hD
      have eqn : deriv (stableSmooth μ f r) = fun x => C*stableSmooth μ g b x := by
        funext x
        rw [show stableSmooth μ f r = stableSmooth μ P b from funext (fun v => (stableSmooth_compose hμ ha h hb.le hb.le hr.le hsum v).symm),
          (stableSmooth_space_derivative hμ ha hP hb x).deriv]
        unfold stableSmooth
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ (fun y => hfg _))
      rw [eqn]
      exact contDiff_const.mul (ih hb hg)
  obtain ⟨C,hC,g,hg,hfg⟩ := unit_lipschitz_factor hf
  have eqn : stableSmooth μ f σ = fun x => C*stableSmooth μ g σ x := by
    funext x
    unfold stableSmooth
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun y => hfg _))
  rw [eqn]
  exact contDiff_const.mul (contDiff_infty.mpr fun n => H n hσ hg)

/-- Uniform second derivative bound for the actual stable smoothing of a 1-Lipschitz function. -/
theorem abs_deriv_deriv_stableSmooth_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {α σ : ℝ}
    (hμ : IsStandardStableLaw α μ) (ha : 1 < α) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hσ : 0 < σ) (x : ℝ) :
    |deriv (deriv (stableSmooth μ f σ)) x| ≤ (∫ y, |deriv (stableDensity μ) y|)/σ := by
  simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (div_nonneg (integral_nonneg fun _ => abs_nonneg _) hσ.le)] using
    norm_deriv_le_of_lipschitz (x₀ := x) (stableSmooth_gradient_lipschitz hμ ha hf hσ)

end StablePAM
