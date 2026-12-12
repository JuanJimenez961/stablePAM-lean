import StablePAM.Moments.BoundedCouplingLimits
import StablePAM.Solution.MildSmall
import StablePAM.Moments.Moment218

/-! Relative moment and cutoff-difference estimates for the spatial integral of
the last point-source kernel of a two-atom coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {B : Measure X} [SFinite B] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integration preserves a relative moment bound against a positive deterministic
profile. The measure weighted by the profile gives the sharp power of its mass. -/
theorem relative_moment_lintegral {p : ℝ} (hp : 1<p) {K : ℝ≥0∞} {g : X → ℝ≥0∞}
    (mg : Measurable g) (hg0 : ∀ x,g x≠0) (hgt : ∀ x,g x≠∞)
    {F : Ω × X → ℝ≥0∞} (mF : Measurable F) (hF : ∀ x,(∫⁻ ω,F (ω,x)^p ∂P) ≤ K*g x^p) :
    (∫⁻ ω,(∫⁻ x,F (ω,x) ∂B)^p ∂P) ≤ K*(∫⁻ x,g x ∂B)^p := by
  let μ := B.withDensity g
  let D := fun z : Ω × X => F z / g z.2
  have mD : Measurable D := mF.div (mg.comp measurable_snd)
  have hp0 := zero_lt_one.trans hp
  have hD (ω : Ω) : (∫⁻ x,F (ω,x) ∂B) = ∫⁻ x,D (ω,x) ∂μ := by
    change _ = ∫⁻ x,D (ω,x) ∂B.withDensity g
    rw [lintegral_withDensity_eq_lintegral_mul B mg (show Measurable (fun x => D (ω,x)) from mD.comp (measurable_const.prodMk measurable_id))]
    apply lintegral_congr
    intro x
    change F (ω,x) = g x*(F (ω,x)/g x)
    rw [mul_comm,ENNReal.div_mul_cancel (hg0 x) (hgt x)]
  have hrow (ω : Ω) : (∫⁻ x,F (ω,x) ∂B)^p ≤ (∫⁻ x,D (ω,x)^p ∂μ)*(μ univ)^(p-1) := by
    have H := ENNReal.rpow_le_rpow (lintegral_rpow_le_rpow_lintegral_mul (μ := μ) (f := fun x => D (ω,x))
      (mD.comp (measurable_const.prodMk measurable_id) : Measurable (fun x => D (ω,x))) zero_lt_one hp) hp0.le
    rw [hD ω]
    simpa only [ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne',ENNReal.rpow_one,show (1-1/p)*p=p-1 by field_simp] using H
  have hcol (x : X) : (∫⁻ ω,D (ω,x)^p ∂P) ≤ K := by
    have h0 := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hg0 x)) hp0.le).ne'
    have ht := ENNReal.rpow_ne_top_of_nonneg hp0.le (hgt x)
    change (∫⁻ ω,(F (ω,x)/g x)^p ∂P) ≤ K
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (show Measurable (fun ω => F (ω,x)^p) from (mF.comp (measurable_id.prodMk measurable_const)).pow_const p)]
    calc
      _ ≤ (K*g x^p)*(g x^p)⁻¹ := mul_le_mul' (hF x) le_rfl
      _ = _ := by rw [mul_assoc,ENNReal.mul_inv_cancel h0 ht,mul_one]
  have hmass : μ univ = ∫⁻ x,g x ∂B := by exact (withDensity_apply g MeasurableSet.univ).trans (by rw [Measure.restrict_univ])
  calc
    _ ≤ ∫⁻ ω,(∫⁻ x,D (ω,x)^p ∂μ)*μ univ^(p-1) ∂P := lintegral_mono hrow
    _ = (∫⁻ x,∫⁻ ω,D (ω,x)^p ∂P ∂μ)*μ univ^(p-1) := by
      rw [lintegral_mul_const _ (mD.pow_const p).lintegral_prod_right',lintegral_lintegral_swap (mD.pow_const p).aemeasurable]
    _ ≤ (K*μ univ)*μ univ^(p-1) := mul_le_mul' ((lintegral_mono hcol).trans_eq (lintegral_const K)) le_rfl
    _ = _ := by
      rw [mul_assoc,← hmass]
      congr 1
      calc
        _ = (μ univ)^1*(μ univ)^(p-1) := by rw [ENNReal.rpow_one]
        _ = (μ univ)^(1+(p-1)) := (ENNReal.rpow_add_of_nonneg 1 (p-1) zero_le_one (sub_nonneg.mpr hp.le)).symm
        _ = _ := by congr 1; ring

attribute [local irreducible] cutoffKernel
variable {d : ℕ} {α β p s t M a : ℝ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

theorem bounded_integrated_kernel_moment (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hβ : 0≤β) (hM : 1≤M) (hβM : β^p≤M) (ha : a ∈ Ioc (0:ℝ) 1) (hp : α<p)
    (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (hst : s<t) (y : Fin d → ℝ) (W : Measure (Fin d → ℝ)) [SFinite W] :
    (∫⁻ ω,(∫⁻ x,cutoffKernel α β a 1 (N ω) s y (t,x) ∂W)^p ∂P) ≤
    ENNReal.ofReal (2*Real.exp (boundedSmallMarkRate d α p M*(t-s)))*(∫⁻ x,heat (t-s) x y ∂W)^p := by
  apply relative_moment_lintegral (hα.trans hp)
    (measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
    (fun x => heat_ne_zero (sub_pos.mpr hst) x y) (fun x => heat_ne_top _ x y)
    ((measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := 1) s y).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  exact fun x => bounded_small_kernel_moment hN hα hβ hM hβM ha hp hp2 hd y (t,x) hst.le

/-- The corresponding spatially integrated cutoff differences satisfy the same
rate and relative heat-mass bound, even when the window has zero mass. -/
theorem bounded_integrated_kernel_cauchy (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hβ : 0≤β) (hM : 1≤M) (hβM : β^p≤M) {a' : ℝ} (ha' : 0<a') (hle : a'≤a) (ha : a≤1) (hp : α<p)
    (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (hst : s<t) (y : Fin d → ℝ) (W : Measure (Fin d → ℝ)) [SFinite W]
    (hW : (∫⁻ x,heat (t-s) x y ∂W)≠∞) :
    let U := fun k ω => ∫⁻ x,cutoffKernel α β k 1 (N ω) s y (t,x) ∂W
    (∫⁻ ω,‖(U a' ω).toReal-(U a ω).toReal‖ₑ^p ∂P) ≤
    (ENNReal.ofReal (β^p*a^(p-α))*ENNReal.ofReal (2*Real.exp (boundedSmallMarkRate d α p M*(t-s))))*
      (∫⁻ x,heat (t-s) x y ∂W)^p := by
  intro U
  let F := fun k (z : Ω × (Fin d → ℝ)) => cutoffKernel α β k 1 (N z.1) s y (t,z.2)
  have mF (k : ℝ) : Measurable (F k) :=
    (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := k) (b := 1) s y).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have fin (k : ℝ) (hk : k∈Ioc (0:ℝ) 1) : ∀ᵐ ω ∂P, U k ω < ∞ := by
    apply ae_lt_top ((mF k).lintegral_prod_right' (ν := W))
    rw [lintegral_lintegral_swap (mF k).aemeasurable]
    simpa only [F,lintegral_cutoffKernel hN hα hβ hk.1 hk.2 hst.le] using hW
  let D := fun z => ‖(F a' z).toReal-(F a z).toReal‖ₑ
  have mD : Measurable D := ((mF a').ennreal_toReal.sub (mF a).ennreal_toReal).eNorm
  refine (lintegral_mono_ae (g := fun ω => (∫⁻ x,D (ω,x) ∂W)^p) ?_).trans ?_
  · filter_upwards [fin a' ⟨ha',hle.trans ha⟩,fin a ⟨ha'.trans_le hle,ha⟩] with ω h1 h2
    apply ENNReal.rpow_le_rpow _ (zero_lt_one.trans (hα.trans hp)).le
    have m (k:ℝ) : Measurable (fun x => F k (ω,x)) := (mF k).comp (measurable_const.prodMk measurable_id)
    rw [show (U a' ω).toReal = _ from (integral_toReal (m a').aemeasurable (ae_lt_top (m a') h1.ne)).symm,
      show (U a ω).toReal = _ from (integral_toReal (m a).aemeasurable (ae_lt_top (m a) h2.ne)).symm,
      ← integral_sub (integrable_toReal_of_lintegral_ne_top (m a').aemeasurable h1.ne) (integrable_toReal_of_lintegral_ne_top (m a).aemeasurable h2.ne)]
    exact eNorm_integral_le_lintegral_eNorm _
  · apply relative_moment_lintegral (hα.trans hp)
      (measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      (fun x => heat_ne_zero (sub_pos.mpr hst) x y) (fun x => heat_ne_top _ x y) mD
    intro x
    exact (bounded_small_kernel_cauchy hN hα hβ hM hβM ha' hle ha hp hp2 hd y (t,x) hst.le).trans_eq (mul_assoc _ _ _).symm

theorem bounded_integrated_kernel_limit (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hβ : 0≤β) (hM : 1≤M) (hβM : β^p≤M) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (hst : s<t) (y : Fin d → ℝ) (B : Measure (Fin d → ℝ)) [SFinite B]
    (hB : (∫⁻ x,heat (t-s) x y ∂B)≠∞) :
    let W := ENNReal.ofReal (2*Real.exp (boundedSmallMarkRate d α p M*(t-s)))*(∫⁻ x,heat (t-s) x y ∂B)^p
    let U := fun k ω => ∫⁻ x,cutoffKernel α β k 1 (N ω) s y (t,x) ∂B
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P, eLpNorm Z (ENNReal.ofReal p) P ≤ W^(1/p) ∧
      (∀ a ∈ Ioc (0:ℝ) 1, eLpNorm (fun ω => (U a ω).toReal-Z ω) (ENNReal.ofReal p) P ≤
        ((ENNReal.ofReal (β^p)*W)*ENNReal.ofReal (a^(p-α)))^(1/p)) ∧
      Tendsto (fun a => eLpNorm (fun ω => (U a ω).toReal-Z ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  intro W U
  have hW : W≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans (hα.trans hp)).le hB)
  apply lp_limit_with_moment_rate (hα.trans hp) (sub_pos.mpr hp) U (fun k =>
    ((measurable_cutoffKernel (N := N) (α := α) (β := β) (a := k) (b := 1) s y).comp
      (show Measurable (fun z : Ω × (Fin d → ℝ) => ((t,z.2),z.1)) from (measurable_const.prodMk measurable_snd).prodMk measurable_fst)).lintegral_prod_right')
    hW (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW)
    (fun k hk => bounded_integrated_kernel_moment hN hα hβ hM hβM hk hp hp2 hd hst y B)
  intro a' ha' a ha hle
  apply (bounded_integrated_kernel_cauchy hN hα hβ hM hβM ha'.1 hle ha.2 hp hp2 hd hst y B hB).trans_eq
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hβ _)]; dsimp only [W]; ac_rfl

end StablePAM
