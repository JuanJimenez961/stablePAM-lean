import StablePAM.Comparison.AbsoluteGenerator
import StablePAM.Comparison.AbsoluteGeneratorPositive
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The stable jump generator on the smoothed absolute value in (4.22). -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace StablePAM

noncomputable def smoothedAbs (μ : Measure ℝ) (σ x : ℝ) : ℝ := ∫ y, |x+σ*y| ∂μ

noncomputable def oneSidedGenerator (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f (x+z) - f x - z * deriv f x ∂levyMeasure α

private lemma sign_measurable : Measurable Real.sign := by
  have eqn : Real.sign = fun x : ℝ => if x < 0 then -1 else if x = 0 then 0 else 1 := by
    funext x
    rcases lt_trichotomy x 0 with h|rfl|h <;> simp [*,Real.sign_of_neg,Real.sign_of_pos] <;> grind
  rw [eqn]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

private lemma ae_shift_ne_zero {μ : Measure ℝ} [NullSingletonClass μ] {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∀ᵐ y ∂μ, x+σ*y ≠ 0 := by
  filter_upwards [Measure.ae_ne μ (-x/σ)] with y hy
  intro h
  exact hy ((eq_div_iff hσ.ne').mpr (by linarith [mul_comm σ y]))

private lemma absJump_nonneg (v z : ℝ) : 0 ≤ |v+z| - |v| - z*Real.sign v := by
  rcases lt_trichotomy v 0 with h|rfl|h
  · rw [Real.sign_of_neg h,abs_of_neg h]
    linarith [neg_le_abs (v+z)]
  · simp
  · rw [Real.sign_of_pos h,abs_of_pos h]
    linarith [le_abs_self (v+z)]

/-- Formula (4.22) with the actual derivative of the smoothed function.
The law has a finite first moment and the indicated negative moment is integrable. -/
theorem oneSidedGenerator_smoothedAbs {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hfirst : Integrable (fun y : ℝ => y) μ) {α σ : ℝ} (hα : 1 < α) (hσ : 0 < σ)
    (x : ℝ) (hint : Integrable (fun y => absoluteGeneratorWeight α (x+σ*y)) μ) :
    oneSidedGenerator α (smoothedAbs μ σ) x =
      2/(α-1) * ∫ y, absoluteGeneratorWeight α (x+σ*y) ∂μ := by
  let u := fun z y : ℝ => |z+σ*y|
  let sign := fun y => Real.sign (x+σ*y)
  let D := fun y z : ℝ => |x+σ*y+z| - |x+σ*y| - z*sign y
  have hi (z) : Integrable (u z) μ := ((integrable_const z).add (hfirst.const_mul σ)).abs
  have hs : Measurable sign := sign_measurable.comp (by fun_prop : Measurable fun y : ℝ => x+σ*y)
  have hlip (y : ℝ) : LipschitzOnWith (Real.nnabs 1) (fun z => u z y) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ v _
    simpa [u,Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (z+σ*y) (v+σ*y)
  have hd : ∀ᵐ y ∂μ, HasDerivAt (fun z => u z y) (sign y) x := by
    filter_upwards [ae_shift_ne_zero hσ x] with y hy
    have ha := (hasDerivAt_id x).add_const (σ*y)
    rcases lt_or_gt_of_ne hy with h|h
    · simpa [u,sign,Real.sign_of_neg h,Function.comp_def] using (hasDerivAt_abs_neg h).comp x ha
    · simpa [u,sign,Real.sign_of_pos h,Function.comp_def] using (hasDerivAt_abs_pos h).comp x ha
  obtain ⟨his,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := u) (F' := sign)
    (bound := fun _ => (1:ℝ)) (univ_mem : univ ∈ 𝓝 x)
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi x) hs.aestronglyMeasurable
    (Eventually.of_forall hlip) (integrable_const _) hd
  have hder' : deriv (smoothedAbs μ σ) x = ∫ y, sign y ∂μ := hder.deriv
  have hD : Measurable (Function.uncurry D) := by
    change Measurable fun yz : ℝ × ℝ => |x+σ*yz.1+yz.2| - |x+σ*yz.1| - yz.2*sign yz.1
    exact (by fun_prop : Measurable fun yz : ℝ × ℝ => |x+σ*yz.1+yz.2| - |x+σ*yz.1|).sub
      (measurable_snd.mul (hs.comp measurable_fst))
  have hv (y : ℝ) (hy : x+σ*y ≠ 0) :
      ∫ z, D y z ∂levyMeasure α = 2/(α-1) * absoluteGeneratorWeight α (x+σ*y) := by
    have h := integral_abs_jump α (x+σ*y) hα hy
    by_cases hneg : x+σ*y < 0 <;> simpa [D,sign,absoluteGeneratorWeight,hneg] using h
  have hprod : Integrable (Function.uncurry D) (μ.prod (levyMeasure α)) := by
    apply (integrable_prod_iff hD.aestronglyMeasurable).mpr
    refine ⟨(ae_shift_ne_zero hσ x).mono (fun y hy => integrable_abs_jump α _ hα hy),?_⟩
    apply (hint.const_mul (2/(α-1))).congr
    filter_upwards [ae_shift_ne_zero hσ x] with y hy
    change _ = ∫ z, ‖D y z‖ ∂levyMeasure α
    simp only [Real.norm_eq_abs,show ∀ z, |D y z| = D y z from fun z => abs_of_nonneg (absJump_nonneg _ _)]
    exact (hv y hy).symm
  have e (z : ℝ) : smoothedAbs μ σ (x+z) - smoothedAbs μ σ x - z*deriv (smoothedAbs μ σ) x =
      ∫ y, D y z ∂μ := by
    rw [hder',← integral_const_mul]
    change (∫ y, u (x+z) y ∂μ) - (∫ y, u x y ∂μ) - _ = _
    rw [← integral_sub (hi (x+z)) (hi x)]
    change (∫ y, (u (x+z) - u x) y ∂μ) - _ = _
    rw [← integral_sub ((hi (x+z)).sub (hi x)) (his.const_mul z)]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [D,u,Pi.sub_apply,add_right_comm x z (σ*y)]
  unfold oneSidedGenerator
  simp_rw [e]
  rw [← integral_integral_swap hprod,← integral_const_mul]
  exact integral_congr_ae ((ae_shift_ne_zero hσ x).mono hv)
/-- A bounded Lebesgue density controls the singularity of (4.22) for α < 2. -/
theorem integrable_absoluteGeneratorWeight {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C:ℝ≥0∞) • volume) {α σ : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hσ : 0 < σ) (x : ℝ) : Integrable (fun y => absoluteGeneratorWeight α (x+σ*y)) μ := by
  let a := (1 - (-x))/(-σ)
  let b := (0 - (-x))/(-σ)
  let f := fun y : ℝ => (-x + (-σ)*y)^(1-α)
  have base := (intervalIntegral.intervalIntegrable_rpow' (a := (1:ℝ)) (b := (0:ℝ))
    (by linarith : -1 < 1-α)).comp_add_left (-x)
  have localInt : IntervalIntegrable f volume a b := base.comp_mul_left (c := -σ)
  have hv : Integrable ((Ioc a b).indicator f) volume := (integrable_indicator_iff measurableSet_Ioc).mpr localInt.1
  have hi : Integrable ((Ioc a b).indicator f) μ := (hv.smul_measure_nnreal (c := C)).mono_measure hμ
  have hme : Measurable fun y => absoluteGeneratorWeight α (x+σ*y) := by
    unfold absoluteGeneratorWeight
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  apply Integrable.mono' (g := fun y => 1 + ‖(Ioc a b).indicator f y‖)
    ((integrable_const (1:ℝ)).add hi.norm) hme.aestronglyMeasurable
  apply ae_of_all
  intro y
  by_cases hu : x+σ*y < 0
  · rw [absoluteGeneratorWeight,ite_eq_left hu,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    by_cases hv : y ∈ Ioc a b
    · simp only [indicator_of_mem hv,f,Real.norm_eq_abs,neg_mul,← neg_add]
      linarith [le_abs_self ((-(x+σ*y))^(1-α))]
    · have hyb : y ≤ b := (le_div_iff_of_neg (neg_neg_of_pos hσ)).mpr (by linarith)
      have hya : y ≤ a := le_of_not_gt (fun h => hv ⟨h,hyb⟩)
      have hh := (le_div_iff_of_neg (neg_neg_of_pos hσ)).mp hya
      have hab : 1 ≤ -(x+σ*y) := by linarith
      simpa only [indicator_of_notMem hv,norm_zero,add_zero] using
        (Real.rpow_le_one_of_one_le_of_nonpos hab (by linarith : 1-α ≤ 0))
  · simp only [absoluteGeneratorWeight,ite_eq_right hu,norm_zero]; positivity

/-- Uniform positivity for the actual jump generator of the smoothed absolute value.
The density, first moment, full support and clock bounds are explicit law inputs. -/
theorem smoothedAbs_generator_uniform_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {C : ℝ≥0} (hμ : μ ≤ (C:ℝ≥0∞) • volume)
    (hfirst : Integrable (fun y : ℝ => y) μ) (σ : ℝ → ℝ → ℝ)
    {α K t R₀ σLo σHi : ℝ} (hα : 1 < α) (hα2 : α < 2) (hK : 0 < K) (ht : 0 ≤ t) (hLo : 0 < σLo)
    (hclock : ∀ R ≥ R₀, ∀ s ∈ Icc (t / 2) (3*t/4), σLo ≤ σ R s ∧ σ R s ≤ σHi) :
    ∃ A B : ℝ, (K+1)/σLo < A ∧ A < B ∧ 0 < μ.real (Icc (-B) (-A)) ∧
      0 < absoluteGeneratorLowerConstant μ α K σHi A B ∧ ∀ R ≥ R₀,
        absoluteGeneratorLowerConstant μ α K σHi A B ≤
          sInf ((fun sx : ℝ × ℝ => oneSidedGenerator α (smoothedAbs μ (σ R sx.1)) sx.2) ''
            (Icc (t/2) (3*t/4) ×ˢ Icc (-K) K)) := by
  let : NullSingletonClass μ := ⟨fun x => le_antisymm ((hμ {x}).trans (by simp)) bot_le⟩
  apply absoluteGenerator_uniform_positive μ σ (fun R s x => oneSidedGenerator α (smoothedAbs μ (σ R s)) x) hα hK ht hLo hclock
  intro R hR s hs x _
  have hσ := hLo.trans_le (hclock R hR s hs).1
  have hi := integrable_absoluteGeneratorWeight hμ hα hα2 hσ x
  exact ⟨hi,oneSidedGenerator_smoothedAbs hfirst hα hσ x hi⟩

end StablePAM
