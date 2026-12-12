import StablePAM.Moments.SmallKernelChaosDifference
import StablePAM.Moments.SmallKernelChaosIdentity
import StablePAM.Moments.SmallKernelChaosSeries

/-! The summed point-source kernel bounds (2.15) and (2.16), with the common
explicit coefficient from (2.17). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StablePAM

/-- The finite coefficient shared by both point-source kernel estimates. -/
noncomputable def smallKernelCutoffConstant (d : ℕ) (α p T : ℝ) : ℝ :=
  ∑' n : ℕ, (n:ℝ) * smallKernelChaosConstant d α p T n

theorem hasSum_smallKernelCutoffConstant {d : ℕ} {α p T : ℝ}
    (hα : 1<α) (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (hT : 0≤T) :
    HasSum (fun n : ℕ => (n:ℝ)*smallKernelChaosConstant d α p T n) (smallKernelCutoffConstant d α p T) := by
  apply Summable.hasSum
  simpa using smallKernelChaosConstant_summable (d := d) hα (β := 1) zero_le_one hp hp2 hd hT 1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a' a b p s T : ℝ}

/-- Equation (2.16) for two kernels built from the same noise and any common
upper cutoff b ≤ 1. -/
theorem smallKernel_cutoff_difference_explicit (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1<α) (hβ : 0≤β) (hβ1 : β≤1) (ha' : 0<a') (haa : a'≤a) (hab : a≤b) (hb : b≤1)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ))
    (hs : s<q.1) (hT : q.1-s≤T) :
    eLpNorm (fun ω => (cutoffKernel α β a' b (N ω) s y q).toReal -
        (cutoffKernel α β a b (N ω) s y q).toReal) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (smallKernelCutoffConstant d α p T * β * a^((p-α)/p)) * heat (q.1-s) q.2 y := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le⟩
  obtain ⟨U,Z,hU,_,hz,hpoint⟩ := smallKernelChaos_hasSum_Lp hN hα hβ ha' (haa.trans hab) hb hp hp2 hd y q hs
  obtain ⟨V,W,hV,_,hw,hpoint'⟩ := smallKernelChaos_hasSum_Lp hN hα hβ (ha'.trans_le haa) hab hb hp hp2 hd y q hs
  let H := heat (q.1-s) q.2 y
  have hH : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : (fun ω => (cutoffKernel α β a' b (N ω) s y q).toReal -
      (cutoffKernel α β a b (N ω) s y q).toReal) =ᵐ[P] (fun ω => (Z-W) ω) := by
    filter_upwards [hpoint,hpoint',ae_hasSum_smallKernelChaos hN hα hβ ha' (haa.trans hab) s y q hs.le,
      ae_hasSum_smallKernelChaos hN hα hβ (ha'.trans_le haa) hab s y q hs.le,Lp.coeFn_sub Z W] with ω hu hv hk hk' hs'
    simp only [hs',Pi.sub_apply,hu.2.unique hk,hv.2.unique hk']
  rw [eLpNorm_congr_ae he,← Lp.eNorm_def,← ofReal_norm]
  let A := a^((p-α)/p)
  have hA : 0≤A := Real.rpow_nonneg (ha'.trans_le haa).le _
  have ht := (sub_pos.mpr hs).le.trans hT
  have hc (n : ℕ) : 0≤smallKernelChaosConstant d α p T n := by
    have hg : 0<heatChaosGamma d p := sub_pos.mpr hd
    have hp0 := zero_lt_one.trans (hα.trans hp)
    have hcost : 0≤poissonMomentCost p := by unfold poissonMomentCost; positivity [sub_pos.mpr hp2,sub_pos.mpr (hα.trans hp)]
    unfold smallKernelChaosConstant
    positivity [Real.Gamma_pos_of_pos hg, Real.Gamma_pos_of_pos (show 0<((n:ℝ)+1)*heatChaosGamma d p by positivity),
      heatChaosHp_pos (d := d) (zero_lt_one.trans (hα.trans hp)),sub_pos.mpr hp,zero_lt_one.trans hα]
  have hn (n : ℕ) : ‖U n - V n‖ ≤ ((n:ℝ)*smallKernelChaosConstant d α p T n) * (β*A*H.toReal) := by
    have he' : (fun ω => (U n - V n) ω) =ᵐ[P] (fun ω => smallKernelChaos α β a' b s y n q (N ω) -
        smallKernelChaos α β a b s y n q (N ω)) := by
      filter_upwards [Lp.coeFn_sub (U n) (V n),hU n,hV n] with ω hg hu hv
      simp only [hg,Pi.sub_apply,hu,hv]
    have h := smallKernelChaos_difference_eLpNorm_le_linear hN hα hβ ha' haa hab hb hp hp2 hd y n q hs hT
    rw [← eLpNorm_congr_ae he',← Lp.eNorm_def] at h
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH)) h
    change _ ≤ ENNReal.toReal (ENNReal.ofReal ((n:ℝ)*A) * (ENNReal.ofReal (β^n*smallKernelChaosConstant d α p T n) * H)) at hr
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hA),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hβ _) (hc n))] at hr
    apply hr.trans
    cases n with
    | zero => simp
    | succ n =>
      have hpow : β^(n+1) ≤ β := by simpa [pow_succ] using mul_le_mul_of_nonneg_right (pow_le_one₀ hβ hβ1 (n := n)) hβ
      calc _ = β^(n+1)*(((n+1:ℕ):ℝ)*smallKernelChaosConstant d α p T (n+1)*A*H.toReal) := by ring
           _ ≤ β*(((n+1:ℕ):ℝ)*smallKernelChaosConstant d α p T (n+1)*A*H.toReal) :=
             mul_le_mul_of_nonneg_right hpow (by positivity [hc (n+1)])
           _ = _ := by ring
  have hsum := ((hz.sub hw).norm_le_of_bounded ((hasSum_smallKernelCutoffConstant hα hp hp2 hd ht).mul_right (β*A*H.toReal)) hn)
  change _ ≤ ENNReal.ofReal (smallKernelCutoffConstant d α p T * β * A) * H
  rw [← ENNReal.ofReal_toReal hH,← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  exact hsum.trans_eq (by ring)

/-- A band with identical endpoints gives exactly the deterministic heat kernel. -/
theorem cutoffKernel_empty_band (α β a s : ℝ) (m : Measure (Atom (Fin d → ℝ))) [SFinite m]
    (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) : cutoffKernel α β a a m s y q = heat (q.1-s) q.2 y := by
  unfold cutoffKernel
  rw [sol_eq_mild _ _ _ _ measurable_heat (measurable_weight ..) (isHarmonic_heat s y).measurable]
  simp [mass,link,weight]

/-- Equation (2.15) with exactly the same constant as (2.16). -/
theorem smallKernel_centered_explicit (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1<α) (hβ : 0≤β) (hβ1 : β≤1) (ha : 0<a) (ha1 : a≤1)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ))
    (hs : s<q.1) (hT : q.1-s≤T) :
    eLpNorm (fun ω => (cutoffKernel α β a 1 (N ω) s y q).toReal - (heat (q.1-s) q.2 y).toReal) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (smallKernelCutoffConstant d α p T * β) * heat (q.1-s) q.2 y := by
  simpa only [cutoffKernel_empty_band,Real.one_rpow,mul_one] using
    smallKernel_cutoff_difference_explicit hN hα hβ hβ1 ha ha1 le_rfl le_rfl hp hp2 hd y q hs hT

end StablePAM
