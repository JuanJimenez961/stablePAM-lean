import StablePAM.Moments.SmallKernelChaosLimit
import StablePAM.Moments.SmallKernelChaosTail
import Mathlib.Analysis.Normed.Group.Tannery

/-! The compensated chaos expansion of the small-mark kernel when the positive
lower threshold tends to zero. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace StablePAM

/-- At a fixed endpoint the limit of the finite-band kernel is the sum in Lᵖ
of the individual chaos limits. The same series converges absolutely almost
surely. Both cutoff limits run through all positive thresholds. -/
theorem exists_smallKernelChaos_limit_expansion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β s p : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hβ : 0≤β) (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1)
    (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hs : s<q.1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le⟩
    ∃ (V : ℕ → Lp ℝ (ENNReal.ofReal p) P) (Z : Lp ℝ (ENNReal.ofReal p) P),
      (∀ n, Tendsto (fun a => eLpNorm (fun ω => smallKernelChaos α β a 1 s y n q (N ω) - V n ω)
        (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun a => eLpNorm (fun ω => (cutoffKernel α β a 1 (N ω) s y q).toReal - Z ω)
        (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) ∧
      Summable (fun n => ‖V n‖) ∧ HasSum V Z ∧
      ∀ᵐ ω ∂P, Summable (fun n => |V n ω|) ∧ HasSum (fun n => V n ω) (Z ω) := by
  classical
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le⟩
  let cut (a : ℝ) := if a ∈ Ioc (0:ℝ) 1 then a else 1
  have hc a : cut a ∈ Ioc (0:ℝ) 1 := by
    dsimp only [cut]; split_ifs with h
    · exact h
    · exact ⟨zero_lt_one, le_rfl⟩
  choose V _ hV using fun n => exists_smallKernelChaos_limit hN hα hβ hp hp2 hd y n q hs
  choose U W hu habs hsum hpoint using fun a : ℝ =>
    smallKernelChaos_hasSum_Lp hN hα hβ (hc a).1 (hc a).2 le_rfl hp hp2 hd y q hs
  have hkernel a : ∀ᵐ ω ∂P, W a ω = (cutoffKernel α β (cut a) 1 (N ω) s y q).toReal := by
    filter_upwards [hpoint a,ae_hasSum_smallKernelChaos hN hα hβ (hc a).1 (hc a).2 s y q hs.le] with ω h h'
    exact h.2.unique h'
  have hlim n : Tendsto (fun a => U a n) (𝓝[>] (0:ℝ)) (𝓝 (V n)) := by
    rw [tendsto_iff_edist_tendsto_0]
    apply (hV n).congr'
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with a ha
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [hu a n] with ω he
    simp only [Pi.sub_apply,he,cut,ite_eq_left ha]
  let A n := |β^n * smallKernelChaosConstant d α p (q.1-s) n| * (heat (q.1-s) q.2 y).toReal
  have hA : Summable A := by
    have h := (smallKernelChaosConstant_summable (d := d) hα hβ hp hp2 hd (sub_pos.mpr hs).le 0)
    simp only [pow_zero,one_mul] at h
    exact h.abs.mul_right _
  have hbound a n : ‖U a n‖ ≤ A n := by
    have hh := smallKernelChaos_eLpNorm_le hN hα hβ (hc a).1 (hc a).2 le_rfl hp hp2 hd y n q hs le_rfl
    rw [← eLpNorm_congr_ae (hu a n), ← Lp.eNorm_def] at hh
    have hle := hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl)
    rw [← ENNReal.ofReal_toReal (show heat (q.1-s) q.2 y ≠ ⊤ from ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg] at hle
    simpa only [toReal_eNorm] using ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) hle
  have HV : Summable (fun n => ‖V n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_of_tendsto (tendsto_norm.comp (hlim n)) (Eventually.of_forall (fun a => hbound a n))) hA
  have H := tendsto_tsum_of_dominated_convergence hA hlim (Eventually.of_forall hbound)
  have HW : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (∑' j,V j)) := H.congr fun a => (hsum a).tsum_eq
  have he := tsum_eNorm_ne_top_iff_summable_norm.mpr HV
  refine ⟨V,∑' j,V j,hV,?_,HV,HV.of_norm.hasSum,?_⟩
  · apply (tendsto_iff_edist_tendsto_0.mp HW).congr'
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with a ha
    rw [Lp.edist_def]; apply eLpNorm_congr_ae
    filter_upwards [hkernel a] with ω h
    simp only [Pi.sub_apply,h,cut,ite_eq_left ha]
  · have he' : (∑' n, eLpNorm (fun ω => V n ω) (ENNReal.ofReal p) P) ≠ ⊤ := by
      simpa only [← Lp.eNorm_def] using he
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (Fact.out : 1 ≤ ENNReal.ofReal p) he',
      Lp.hasSum_coeFn_tsum he] with ω h₁ h₂
    exact ⟨h₁,h₂⟩
end StablePAM
