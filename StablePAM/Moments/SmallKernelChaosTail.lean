import StablePAM.Moments.SmallKernelChaosIdentity
import StablePAM.Moments.SmallKernelChaosSeries

/-! Uniform control of finite chaos truncations of the actual positive point-source kernel. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace StablePAM

/-- A deterministic truncation error on a bounded time horizon. -/
noncomputable def smallKernelChaosTail (d : ℕ) (α B p T : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, B^(j+n) * smallKernelChaosConstant d α p T (j+n)

theorem tendsto_smallKernelChaosTail {d : ℕ} {α B p T : ℝ} :
    Tendsto (smallKernelChaosTail d α B p T) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun j => B^j * smallKernelChaosConstant d α p T j)

/-- The partial sums converge in Lᵖ to the actual cutoff kernel. After dividing
by the heat kernel the error is uniform in both endpoints, every positive band
in (0,1], and every coupling 0 ≤ β ≤ B. -/
theorem smallKernelChaos_partial_Lp_error {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β B a b s p T : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hβ : 0≤β) (hB : β≤B) (ha : 0<a) (hab : a≤b) (hb : b≤1) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ))
    (hs : s<q.1) (hT : q.1-s≤T) (n : ℕ) :
    eLpNorm (fun ω => (∑ j ∈ Finset.range n, smallKernelChaos α β a b s y j q (N ω)) -
      (cutoffKernel α β a b (N ω) s y q).toReal) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (smallKernelChaosTail d α B p T n) * heat (q.1-s) q.2 y := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le⟩
  obtain ⟨U,Z,hu,habs,hZ,hpoint⟩ := smallKernelChaos_hasSum_Lp hN hα hβ ha hab hb hp hp2 hd y q hs
  let G := fun j => B^j * smallKernelChaosConstant d α p T j
  let H := heat (q.1-s) q.2 y
  have hH : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have hT0 := (sub_pos.mpr hs).le.trans hT
  have hG : Summable G := by simpa [G] using smallKernelChaosConstant_summable (d := d) hα (hβ.trans hB) hp hp2 hd hT0 0
  have hconst (j : ℕ) : 0≤smallKernelChaosConstant d α p T j := by
    have hg : 0<heatChaosGamma d p := sub_pos.mpr hd
    have hp0 := zero_lt_one.trans (hα.trans hp)
    have hc : 0≤poissonMomentCost p := by unfold poissonMomentCost; positivity [sub_pos.mpr hp2,sub_pos.mpr (hα.trans hp)]
    unfold smallKernelChaosConstant
    positivity [Real.Gamma_pos_of_pos hg, Real.Gamma_pos_of_pos (show 0<((j:ℝ)+1)*heatChaosGamma d p by positivity),
      heatChaosHp_pos (d := d) hp0, sub_pos.mpr hp, zero_lt_one.trans hα]
  have hn (j : ℕ) : ‖U j‖ ≤ G j * H.toReal := by
    have h := smallKernelChaos_eLpNorm_le hN hα hβ ha hab hb hp hp2 hd y j q hs hT
    rw [← eLpNorm_congr_ae (hu j), ← Lp.eNorm_def] at h
    have v := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH) h
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hβ _) (hconst _))] at v
    exact v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ hB _) (hconst _)) ENNReal.toReal_nonneg)
  let S := ∑ j ∈ Finset.range n, U j
  have eq : (fun ω => (∑ j ∈ Finset.range n, smallKernelChaos α β a b s y j q (N ω)) -
      (cutoffKernel α β a b (N ω) s y q).toReal) =ᵐ[P] (fun ω => (S-Z) ω) := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) U, Lp.coeFn_sub S Z,ae_all_iff.mpr hu,
      hpoint, ae_hasSum_smallKernelChaos hN hα hβ ha hab s y q hs.le] with ω hsum hsub hv hpoint hkernel
    simp only [hsub, Pi.sub_apply,S,hsum,hv, hpoint.2.unique hkernel]
  rw [eLpNorm_congr_ae eq,← Lp.eNorm_def]
  have he : S + ∑' j, U (j+n) = Z := (hZ.summable.sum_add_tsum_nat_add n).trans hZ.tsum_eq
  have hsub : S-Z = -(∑' j, U (j+n)) := by rw [← he]; abel
  rw [hsub,← ofReal_norm,norm_neg]
  change _ ≤ ENNReal.ofReal (smallKernelChaosTail d α B p T n) * H
  rw [← ENNReal.ofReal_toReal hH,
    ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have hu' := (summable_nat_add_iff n).mpr habs
  have hg' := (summable_nat_add_iff n).mpr hG
  exact (norm_tsum_le_tsum_norm hu').trans ((hu'.tsum_le_tsum (fun j => hn (j+n)) (hg'.mul_right H.toReal)).trans_eq
    (tsum_mul_right (a := H.toReal)))

end StablePAM
