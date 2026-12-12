import StablePAM.Moments.SmallKernelChaos
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Identification of the compensated chaos expansion with the positive point-source kernel.
The first-moment error has a factorial tail for every fixed mark band of finite mass. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ}
private abbrev Pt := ℝ × (Fin d → ℝ)
private abbrev At := Atom (Fin d → ℝ)
private noncomputable def kernelPartial (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pt (d:=d)) (m : Measure (At (d:=d))) : ℝ :=
  ∑ i ∈ Finset.range n, smallKernelChaosVersion α β a b s y i q m

private noncomputable def kernelRemainder (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pt (d:=d)) (m : Measure (At (d:=d))) : ℝ :=
  profileVersion α (weight β a b) s (kprof heat s y) (mass α β a b) q m - kernelPartial α β a b s y n q m

private lemma remainder_meas (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) :
    Measurable (uncurry (kernelRemainder α β a b s y n)) :=
  (measurable_profileVersion α (measurable_weight ..) s _ (isHarmonic_heat s y).measurable).sub
    (Finset.measurable_sum _ (fun i _ => measurable_smallKernelChaosVersion α β a b s y i))

private lemma remainder_pred (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pt (d:=d)) (v : At (d:=d)) (m : Measure (At (d:=d))) (h : q.1≤v.1) :
    kernelRemainder α β a b s y n q (m+Measure.dirac v) = kernelRemainder α β a b s y n q m := by
  simp only [kernelRemainder,kernelPartial,profileVersion_add_dirac _ _ _ _ _ _ _ _ h,
    smallKernelChaosVersion_add_dirac _ _ _ _ _ _ _ _ _ _ h]

private noncomputable def kernelFactor (K : ℝ) (n : ℕ) (τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal K ^n * ENNReal.ofReal ((max τ 0)^n / n.factorial)

private lemma integrate_kernelFactor (K s : ℝ) (n : ℕ) (q : Pt (d:=d)) (y : Fin d → ℝ) :
    ENNReal.ofReal K * (∫⁻ r in Ioo s q.1,∫⁻ z,
      heat (q.1-r) q.2 z * (kernelFactor K n (r-s)*heat (r-s) z y)) =
    kernelFactor K (n+1) (q.1-s) * heat (q.1-s) q.2 y := by
  have he (r : ℝ) (hr : r ∈ Ioo s q.1) :
      (∫⁻ z, heat (q.1-r) q.2 z * (kernelFactor K n (r-s)*heat (r-s) z y)) =
      (ENNReal.ofReal K^n * heat (q.1-s) q.2 y) * ENNReal.ofReal ((max (r-s) 0)^n / n.factorial) := by
    simp_rw [mul_left_comm (heat (q.1-r) q.2 _)]
    rw [lintegral_const_mul' _ _ (show kernelFactor K n (r-s) ≠ ∞ by unfold kernelFactor; finiteness),
      isTransitionDensity_heat.chapman_kolmogorov _ _ _ _ (sub_pos.mpr hr.2) (sub_pos.mpr hr.1),
      show q.1-r+(r-s)=q.1-s by ring,kernelFactor]
    ac_rfl
  rw [setLIntegral_congr_fun measurableSet_Ioo he,lintegral_const_mul' _ _
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (show heat (q.1-s) q.2 y≠∞ from ENNReal.ofReal_ne_top)),lintegral_Ioo_pow,kernelFactor,pow_succ (ENNReal.ofReal K)]
  ac_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (At (d:=d))} [IsSFiniteKernel N] {α β a b s : ℝ}

private lemma integrable_profile_kernel_link (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (q : Pt (d:=d)) :
    let w := weight β a b
    let V := profileVersion α w s (kprof heat s y) (mass α β a b)
    ∀ᵐ ω ∂P, Integrable (fun z => fieldLink w s q V z (N ω)) (N ω) ∧
      Integrable (fun z => fieldLink w s q V z (N ω)) (intensity d α) := by
  intro w V
  apply ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink (measurable_weight ..) s q
      (measurable_profileVersion α (measurable_weight ..) s _ (isHarmonic_heat s y).measurable))
    (by simp) (isPredictableFun_fieldLink w s q (profileVersion_add_dirac α w s (kprof heat s y) (mass α β a b)))
  have H := lintegral_profile_link hN (measurable_weight β a b) (isHarmonic_heat s y)
    (mass_nonneg ha hβ hl hab) (lintegral_weight ha hβ hl hab) q
  refine ne_top_of_le_ne_top (H.trans_ne (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)) ?_
  apply lintegral_mono_ae
  filter_upwards [ae_finitize_eq hN] with ω hω
  apply lintegral_mono
  intro z
  simp only [fieldLink,V,profileVersion,hω,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

private lemma remainder_eq_compInt (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt (d:=d))
    (hq : s≤q.1) :
    ∀ᵐ ω ∂P, kernelRemainder α β a b s y (n+1) q (N ω) =
      compInt (fieldLink (weight β a b) s q (kernelRemainder α β a b s y n)) (intensity d α) (N ω) := by
  let w := weight β a b
  let c := mass α β a b
  let V := profileVersion α w s (kprof heat s y) c
  let K := smallKernelChaosVersion α β a b s y
  let F := fun i => fieldLink w s q (K i)
  let J := fieldLink w s q V
  have hU := ae_compInt_profile hN (measurable_weight β a b) (isHarmonic_heat s y)
    (mass_nonneg ha hβ hl hab) (lintegral_weight ha hβ hl hab) q hq ENNReal.ofReal_ne_top
  have hi i := ae_integrable_smallKernelChaos_fieldLink hN ha hβ hl hab s y i q
  filter_upwards [hU,ae_finitize_eq hN,integrable_profile_kernel_link hN ha hβ hl hab s y q,
    ae_all_iff.mpr hi] with ω hU hω hJ hF
  let m := N ω
  let μ := intensity d α
  have hrec i : K (i+1) q m = compInt (F i) μ m := by
    dsimp only [K,F,smallKernelChaosVersion,m,smallKernelChaos]
    rw [hω]; unfold compInt fieldLink smallKernelChaosVersion; rw [hω]
  have hbase : K 0 q m = (kprof heat s y q).toReal := rfl
  have hu : V q m = (kprof heat s y q).toReal + compInt J μ m := by
    dsimp only [V,profileVersion,m]; rw [hω]
    exact (eq_add_of_sub_eq' hU.symm)
  have e : fieldLink w s q (kernelRemainder α β a b s y n) =
      fun z m => J z m - ∑ i ∈ Finset.range n, F i z m := by
    funext z m
    simp only [J,F,V,K,fieldLink,kernelRemainder,kernelPartial,mul_sub,Finset.mul_sum,w,c]
  have hsum : compInt (fun z m => ∑ i ∈ Finset.range n,F i z m) μ m =
      ∑ i ∈ Finset.range n,compInt (F i) μ m := by
    unfold compInt
    rw [integral_finsetSum (f := fun i z => F i z m) (Finset.range n) (fun i _ => (hF i).1),
      integral_finsetSum (f := fun i z => F i z m) (Finset.range n) (fun i _ => (hF i).2),Finset.sum_sub_distrib]
  change V q m - (∑ i ∈ Finset.range (n+1), K i q m) = _
  rw [e,compInt_sub hJ.1 (integrable_finsetSum _ fun i _ => (hF i).1)
    hJ.2 (integrable_finsetSum _ fun i _ => (hF i).2),hsum,Finset.sum_range_succ',hbase,hu]
  simp only [hrec]
  ring

private theorem kernelRemainder_moment (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt (d:=d))
    (hq : s≤q.1) :
    (∫⁻ ω, ‖kernelRemainder α β a b s y n q (N ω)‖ₑ ∂P) ≤
      kernelFactor (2*mass α β a b) n (q.1-s) * heat (q.1-s) q.2 y := by
  let c := mass α β a b
  let w := weight β a b
  have hc : 0≤c := mass_nonneg ha hβ hl hab
  induction n generalizing q with
  | zero =>
    have H := lintegral_cutoffKernel hN ha hβ hl hab hq q.2 y
    simp only [kernelFactor,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,mul_one,one_mul]
    refine (lintegral_mono_ae ?_).trans H.le
    filter_upwards [ae_finitize_eq hN] with ω hω
    simp only [kernelRemainder,kernelPartial,Finset.range_zero,Finset.sum_empty,sub_zero,profileVersion,hω,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  | succ n ih =>
    let D := kernelRemainder α β a b s y n
    have hE := lintegral_fieldLink_le (N := N) (P := P) (α := α) (measurable_weight β a b) s q
      (remainder_meas α β a b s y n) zero_lt_one
    simp only [ENNReal.rpow_one,lintegral_weight ha hβ hl hab] at hE
    rw [lintegral_congr_ae ((remainder_eq_compInt hN ha hβ hl hab s y n q hq).mono (fun ω e => congrArg (‖·‖ₑ) e))]
    refine (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
      (measurable_fieldLink (measurable_weight β a b) s q (remainder_meas α β a b s y n)) (by simp)
      (isPredictableFun_fieldLink w s q (remainder_pred α β a b s y n))).trans ?_
    refine (mul_le_mul' le_rfl hE).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ← integrate_kernelFactor (2*c) s n q y]
    apply mul_le_mul' le_rfl
    apply setLIntegral_mono' measurableSet_Ioo
    intro r hr
    exact lintegral_mono fun z => mul_le_mul' le_rfl (ih (r,z) hr.1.le)

/-- At any fixed endpoints the truncation after n chaoses has an L¹ error bounded
by the time-ordered factorial tail. The entire finite mark band is allowed. -/
theorem smallKernelChaos_partial_L1_error (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (q : Pt (d:=d)) (hq : s≤q.1) (n : ℕ) :
    (∫⁻ ω, ‖(cutoffKernel α β a b (N ω) s y q).toReal -
      ∑ i ∈ Finset.range n, smallKernelChaos α β a b s y i q (N ω)‖ₑ ∂P) ≤
      ENNReal.ofReal ((2*mass α β a b*(q.1-s))^n/n.factorial) * heat (q.1-s) q.2 y := by
  have H := kernelRemainder_moment hN ha hβ hl hab s y n q hq
  have he : kernelFactor (2*mass α β a b) n (q.1-s) = ENNReal.ofReal ((2*mass α β a b*(q.1-s))^n/n.factorial) := by
    rw [kernelFactor,max_eq_left (sub_nonneg.mpr hq),← ENNReal.ofReal_pow (mul_nonneg (by norm_num) (mass_nonneg ha hβ hl hab)),
      ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) (mass_nonneg ha hβ hl hab)) n),mul_pow (2*mass α β a b) (q.1-s)]
    congr 1;ring
  rw [he] at H
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) H
  filter_upwards [ae_finitize_eq hN] with ω hω
  simp only [kernelRemainder,kernelPartial,profileVersion,smallKernelChaosVersion,hω,cutoffKernel]
  rfl

/-- On the original Poisson space, the series of recursively compensated chaoses
converges absolutely to the positive point-source kernel at every fixed endpoint. -/
theorem ae_hasSum_smallKernelChaos (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (q : Pt (d:=d)) (hq : s≤q.1) :
    ∀ᵐ ω ∂P, HasSum (fun n => smallKernelChaos α β a b s y n q (N ω))
      (cutoffKernel α β a b (N ω) s y q).toReal := by
  let K := fun n ω => smallKernelChaos α β a b s y n q (N ω)
  let U := fun ω => (cutoffKernel α β a b (N ω) s y q).toReal
  let D := fun n (ω : Ω) => U ω - ∑ i ∈ Finset.range n,K i ω
  have mK n : Measurable (K n) := (measurable_smallKernelChaos N α β a b s y n).comp (measurable_const.prodMk measurable_id)
  have mU : Measurable U := ((measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := b) s y).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal
  have mD n : Measurable (D n) := mU.sub (Finset.measurable_sum _ (fun i _ => mK i))
  let r := 2*mass α β a b*(q.1-s)
  have hfac : (∑' n : ℕ,ENNReal.ofReal (r^n / (n.factorial:ℝ))) ≠ ∞ :=
    (Real.summable_pow_div_factorial r).tsum_ofReal_ne_top
  have hheat : heat (q.1-s) q.2 y ≠ ∞ := ENNReal.ofReal_ne_top
  have hem : (∑' n,eLpNorm (D n) 1 P) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hfac hheat)
    rw [← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro n
    change eLpNorm (D n) 1 P ≤ ENNReal.ofReal (r^n/(n.factorial:ℝ)) * heat (q.1-s) q.2 y
    rw [eLpNorm_one_eq_lintegral_eNorm (mD n).aestronglyMeasurable]
    exact smallKernelChaos_partial_L1_error hN ha hβ hl hab s y q hq n
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (le_refl (1:ℝ≥0∞)) hem] with ω hω
  have hD : Summable (fun n => D n ω) := hω.of_norm
  have hd (n) : D n ω - D (n+1) ω = K n ω := by simp only [D,Finset.sum_range_succ];ring
  have hK : Summable (fun n => K n ω) := (hD.sub ((summable_nat_add_iff 1).mpr hD)).congr hd
  apply (hasSum_iff_tendsto_nat_of_summable_norm (by simpa only [Real.norm_eq_abs] using hK.abs)).mpr
  have hlim := (tendsto_const_nhds (x := U ω)).sub hD.tendsto_atTop_zero
  simp only [sub_zero] at hlim
  apply hlim.congr
  intro n
  dsimp only [D,U,K]
  ring

end StablePAM
