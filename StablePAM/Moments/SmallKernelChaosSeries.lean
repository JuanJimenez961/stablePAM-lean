import StablePAM.Moments.SmallKernelChaos
import StablePAM.Moments.ChaosGammaSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Absolute convergence of the compensated point-source chaos expansion at positive cutoff. -/
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace StablePAM

/-- The coefficients of (2.17) remain summable with polynomial weights in their
order. At k=1 and β=1 this is the manuscript's series ∑ n cₙ(T). -/
theorem smallKernelChaosConstant_summable {d : ℕ} {α β p T : ℝ} (hα : 1<α) (hβ : 0≤β)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (hT : 0≤T) (k : ℕ) :
    Summable fun n : ℕ => (n:ℝ)^k * β^n * smallKernelChaosConstant d α p T n := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  have hcost : 0 ≤ poissonMomentCost p := by
    unfold poissonMomentCost
    positivity [sub_pos.mpr hp2,sub_pos.mpr (hα.trans hp)]
  exact summable_scaled_gamma_chaos (div_nonneg (mul_nonneg
    (mul_nonneg hcost (heatChaosHp_pos hp0).le) (zero_lt_one.trans hα).le) (sub_pos.mpr hp).le)
    hβ (sub_pos.mpr hd) hp0 hT k

/-- The actual compensated iterates have absolutely summable norms in Lᵖ and
are absolutely summable almost surely at each fixed point. The Lᵖ limit has
the pointwise sum as a representative. -/
theorem smallKernelChaos_hasSum_Lp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β a b s p : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hβ : 0≤β) (ha : 0<a) (hab : a≤b) (hb : b≤1) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hs : s<q.1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le⟩
    ∃ (U : ℕ → Lp ℝ (ENNReal.ofReal p) P) (Z : Lp ℝ (ENNReal.ofReal p) P),
      (∀ n, ∀ᵐ ω ∂P, U n ω = smallKernelChaos α β a b s y n q (N ω)) ∧
      Summable (fun n => ‖U n‖) ∧ HasSum U Z ∧
      ∀ᵐ ω ∂P, Summable (fun n => |smallKernelChaos α β a b s y n q (N ω)|) ∧
        HasSum (fun n => smallKernelChaos α β a b s y n q (N ω)) (Z ω) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le⟩
  let F := fun n ω => smallKernelChaos α β a b s y n q (N ω)
  let A := fun n => β^n * smallKernelChaosConstant d α p (q.1-s) n * (heat (q.1-s) q.2 y).toReal
  have hA : Summable A := by
    simpa [A] using (smallKernelChaosConstant_summable (d := d) hα hβ hp hp2 hd (sub_pos.mpr hs).le 0).mul_right
      (heat (q.1-s) q.2 y).toReal
  have H n : eLpNorm (F n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A n) := by
    have H := smallKernelChaos_eLpNorm_le hN hα hβ ha hab hb hp hp2 hd y n q hs le_rfl
    simpa only [F,A, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (show heat (q.1-s) q.2 y ≠ ⊤ from ENNReal.ofReal_ne_top)] using H
  have hm n : MemLp (F n) (ENNReal.ofReal p) P := (H n).trans_lt ENNReal.ofReal_lt_top
  let U := fun n => (hm n).toLp (F n)
  have hu n : (fun ω => U n ω) =ᵐ[P] F n := (hm n).coeFn_toLp
  have hfin : (∑' n, eLpNorm (F n) (ENNReal.ofReal p) P) ≠ ⊤ :=
    ne_top_of_le_ne_top hA.tsum_ofReal_ne_top (tsum_le_tsum H)
  have he : (∑' n, ‖U n‖ₑ) ≠ ⊤ := by simpa only [U,Lp.eNorm_toLp] using hfin
  have hn := tsum_eNorm_ne_top_iff_summable_norm.mp he
  refine ⟨U,∑' n, U n,hu,hn,hn.of_norm.hasSum,?_⟩
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (Fact.out : 1 ≤ ENNReal.ofReal p) hfin,
    Lp.hasSum_coeFn_tsum he, ae_all_iff.mpr hu] with ω hsum hz hrep
  exact ⟨hsum, hz.congr_fun fun n => (hrep n).symm⟩

end StablePAM
