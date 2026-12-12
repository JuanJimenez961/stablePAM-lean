import StablePAM.Moments.SmallKernelChaosDifference
import StablePAM.Moments.SmallMarkLimit

/-! Limits in Lᵖ of each compensated point-source chaos as the lower mark cutoff decreases to zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace StablePAM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β p s : ℝ}

/-- At fixed endpoints the order-n chaos has an Lᵖ limit through all positive lower cutoffs.
The explicit p-energy error contains the factor n a^(p−α). -/
theorem exists_smallKernelChaos_limit (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (y : Fin d → ℝ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hs : s < q.1) :
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P,
      (∀ a ∈ Ioc (0:ℝ) 1,
        eLpNorm (fun ω => smallKernelChaos α β a 1 s y n q (N ω) - Z ω) (ENNReal.ofReal p) P ≤
        ((n:ℝ≥0∞) * (ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
          ENNReal.ofReal ((q.1-s)^((n:ℝ)*heatChaosGamma d p)) * heat (q.1-s) q.2 y ^ p) *
          ENNReal.ofReal (a^(p-α))) ^ (1/p)) ∧
      Tendsto (fun a => eLpNorm (fun ω => smallKernelChaos α β a 1 s y n q (N ω) - Z ω)
        (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  let F := fun a ω => smallKernelChaos α β a 1 s y n q (N ω)
  let D := (n:ℝ≥0∞) * (ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
      ENNReal.ofReal ((q.1-s)^((n:ℝ)*heatChaosGamma d p)) * heat (q.1-s) q.2 y ^ p)
  have hheat : heat (q.1-s) q.2 y ≠ ∞ := ENNReal.ofReal_ne_top
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le hheat))
  obtain ⟨Z,hZ⟩ := lpLimit_of_moment (P := P) (C := D.toReal) (ha.trans hp) (sub_pos.mpr hp) F
    (fun a hcut => (smallKernelChaos_eLpNorm_le hN ha hβ hcut.1 hcut.2 le_rfl hp hp2 hd
      y n q hs le_rfl).trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hheat).lt_top)
    (by
      intro a' ha' a hcut hle
      apply (smallKernelChaos_difference_p_moment hN ha hβ ha'.1 hle hcut.2 le_rfl hp hp2 hd y n q hs).trans_eq
      rw [ENNReal.ofReal_toReal hD]
      dsimp only [D]
      ac_rfl)
  simp only [ENNReal.ofReal_toReal hD] at hZ
  refine ⟨Z,hZ,?_⟩
  have hpow : Tendsto (fun a : ℝ => a^(p-α)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      ((Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hprod := ENNReal.Tendsto.const_mul (a := D) (ENNReal.tendsto_ofReal hpow) (Or.inr hD)
  have hrate : Tendsto (fun a : ℝ => (D*ENNReal.ofReal (a^(p-α)))^(1/p)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
      using (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp hprod
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate (Eventually.of_forall fun _ => zero_le)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with a ha using hZ a ha

/-- The same limiting coefficient satisfies (2.17) on every finite time horizon.
Its cutoff approximation has the additional factor n^(1/p) a^((p−α)/p). -/
theorem exists_smallKernelChaos_limit_uniform (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (y : Fin d → ℝ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hs : s < q.1) :
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P,
      (∀ T : ℝ, q.1-s ≤ T → eLpNorm Z (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-s) q.2 y) ∧
      (∀ T : ℝ, q.1-s ≤ T → ∀ a ∈ Ioc (0:ℝ) 1,
        eLpNorm (fun ω => smallKernelChaos α β a 1 s y n q (N ω) - Z ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((n:ℝ)^(1/p)*a^((p-α)/p)) *
          (ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-s) q.2 y)) ∧
      Tendsto (fun a => eLpNorm (fun ω => smallKernelChaos α β a 1 s y n q (N ω) - Z ω)
        (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Z,hZ,hlim⟩ := exists_smallKernelChaos_limit hN ha hβ hp hp2 hd y n q hs
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hroot := (one_div_pos.mpr hp0).le
  refine ⟨Z,?_,?_,hlim⟩
  · intro T hT
    let B := ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-s) q.2 y
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [zero_add] using hlim.add_const B)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with a hcut
    let F := fun ω => smallKernelChaos α β a 1 s y n q (N ω)
    let G := fun ω => F ω-Z ω
    have heq : (Z : Ω → ℝ) = F-G := by ext ω; simp [F,G]
    calc
      eLpNorm Z (ENNReal.ofReal p) P = eLpNorm (F-G) (ENNReal.ofReal p) P :=
        congrArg (fun f : Ω → ℝ => eLpNorm f (ENNReal.ofReal p) P) heq
      _ ≤ eLpNorm F (ENNReal.ofReal p) P + eLpNorm G (ENNReal.ofReal p) P :=
        eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal (ha.trans hp).le)
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl (smallKernelChaos_eLpNorm_le hN ha hβ hcut.1 hcut.2 le_rfl hp hp2 hd y n q hs hT)
  · intro T hT a hcut
    apply (hZ a hcut).trans
    rw [mul_right_comm (n : ℝ≥0∞), ENNReal.mul_rpow_of_nonneg _ _ hroot]
    apply mul_le_mul' _ (smallKernelChaos_envelope_root ha hβ hp hp2 hd y n q hs hT)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hcut.1.le _)) hroot,
      Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hcut.1.le _), ← Real.rpow_mul hcut.1.le, mul_one_div]

end StablePAM
