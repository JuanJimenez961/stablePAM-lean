import StablePAM.Auxiliary.IndependentSums
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The finite coloring and localization estimates used for the bounded-set lemma in §5.1. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

/-- Independence within each color suffices; no relation is imposed between different colors. -/
theorem colored_moment_bound {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype κ] [DecidableEq κ] (s : Finset ι) (c : ι → κ)
    {Y : ι → Ω → ℝ} (hind : ∀ k, iIndepFun ((s.filter (fun i => c i = k)).restrict Y) P)
    (hm : ∀ i, Measurable (Y i)) {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2)
    (hL : ∀ i, MemLp (Y i) (ENNReal.ofReal q) P) (hz : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    (∫ ω, |∑ i ∈ s, Y i ω|^q ∂P) ≤ (Fintype.card κ : ℝ)^(q-1) * (2 * ∑ i ∈ s, ∫ ω, |Y i ω|^q ∂P) := by
  classical
  let sk (k : κ) := s.filter (fun i => c i = k)
  let Z (k : κ) (ω : Ω) := ∑ i ∈ sk k, Y i ω
  have hZ (k : κ) := memLp_finsetSum (sk k) (fun i _ => hL i)
  have hq0 : 0 ≤ q := by linarith
  have powInt {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal q) P) : Integrable (fun ω => |X ω|^q) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0] using hX.integrable_norm_rpow'
  have hsum (ω : Ω) : (∑ k, Z k ω) = ∑ i ∈ s, Y i ω := Finset.sum_fiberwise s c _
  have hb (k : κ) : (∫ ω, |Z k ω|^q ∂P) ≤ 2 * ∑ i ∈ sk k, ∫ ω, |Y i ω|^q ∂P := by
    have h := vonBahrEsseen_finset (hind k) (fun i => hm i) hq hq2 (fun i => hL i) (fun i => hz i) Finset.univ
    change (∫ ω, |∑ i : ↥(sk k), Y (i:ι) ω|^q ∂P) ≤ 2 * ∑ i : ↥(sk k), ∫ ω, |Y (i:ι) ω|^q ∂P at h
    simp_rw [Finset.sum_coe_sort (sk k) (fun i => ∫ ω, |Y i ω|^q ∂P)] at h
    have he (ω : Ω) := Finset.sum_coe_sort (sk k) (fun i => Y i ω)
    simp_rw [he] at h
    exact h
  calc
    _ ≤ ∫ ω, (Fintype.card κ : ℝ)^(q-1) * ∑ k, |Z k ω|^q ∂P := by
      apply integral_mono (powInt (memLp_finsetSum s (fun i _ => hL i))) ((integrable_finsetSum _ (fun k _ => powInt (hZ k))).const_mul _)
      intro ω
      change |∑ i ∈ s, Y i ω|^q ≤ _
      rw [← hsum]
      exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hq0).trans (by simpa using Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun k => Z k ω) hq.le)
    _ ≤ (Fintype.card κ : ℝ)^(q-1) * (∑ k, 2 * ∑ i ∈ sk k, ∫ ω, |Y i ω|^q ∂P) := by
      rw [integral_const_mul,integral_finsetSum _ (fun k _ => powInt (hZ k))]
      gcongr with k
      exact hb k
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_fiberwise s c]

/-- The `L¹` norm of a finite localized sum, with the exact dependence on the number
of colors, the total available local `q` moment, and the total localization error. -/
theorem colored_localization_bound {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype κ] [DecidableEq κ] (s : Finset ι) (c : ι → κ)
    {X Y : ι → Ω → ℝ} (hind : ∀ k, iIndepFun ((s.filter (fun i => c i = k)).restrict Y) P)
    (hm : ∀ i, Measurable (Y i)) {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2)
    (hL : ∀ i, MemLp (Y i) (ENNReal.ofReal q) P) (hz : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hX : ∀ i, Integrable (X i) P) {err moment : ℝ}
    (he : (∑ i ∈ s, ∫ ω, |X i ω - Y i ω| ∂P) ≤ err)
    (hM : (∑ i ∈ s, ∫ ω, |Y i ω|^q ∂P) ≤ moment) :
    (∫ ω, |∑ i ∈ s, X i ω| ∂P) ≤ err + ((Fintype.card κ : ℝ)^(q-1) * (2 * moment))^(1/q) := by
  classical
  have hq0 : 0 < q := by linarith
  let S (ω : Ω) := ∑ i ∈ s, Y i ω
  have hS : MemLp S (ENNReal.ofReal q) P := memLp_finsetSum _ (fun i _ => hL i)
  have hpn : Integrable (fun ω => |S ω|^q) P := by simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hS.integrable_norm_rpow'
  have hSY : Integrable S P := hS.integrable (by simpa using hq.le)
  have hE (i : ι) : Integrable (fun ω => |X i ω-Y i ω|) P := ((hX i).sub ((hL i).integrable (by simpa using hq.le))).abs
  have hconv := (convexOn_rpow hq.le).map_integral_le (μ := P) (f := fun ω => |S ω|) (by fun_prop (disch := positivity)) isClosed_Ici (ae_of_all _ fun ω => (by simp only [Set.mem_Ici]; exact abs_nonneg (S ω))) hSY.abs hpn
  have hroot : (∫ ω, |S ω| ∂P) ≤ ((Fintype.card κ : ℝ)^(q-1) * (2 * moment))^(1/q) := by
    have hb := colored_moment_bound s c hind hm hq hq2 hL hz
    have hfinal : (∫ ω, |S ω| ∂P)^q ≤ (Fintype.card κ : ℝ)^(q-1)*(2*moment) :=
      hconv.trans (hb.trans (by gcongr))
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ => abs_nonneg _) q) hfinal (show 0 ≤ 1/q by positivity)
    rwa [← Real.rpow_mul (integral_nonneg fun _ => abs_nonneg _), mul_one_div_cancel hq0.ne',Real.rpow_one] at hr
  calc
    _ ≤ ∫ ω, (∑ i ∈ s, |X i ω-Y i ω|) + |S ω| ∂P := by
      apply integral_mono (integrable_finsetSum s (fun i _ => hX i)).abs ((integrable_finsetSum _ (fun i _ => hE i)).add hSY.abs)
      intro ω
      change |∑ i ∈ s, X i ω| ≤ (∑ i ∈ s, |X i ω-Y i ω|) + |S ω|
      calc
        _ = |(∑ i ∈ s, (X i ω-Y i ω)) + S ω| := by simp [Finset.sum_sub_distrib,S]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs (fun i => X i ω-Y i ω) s) _)
    _ ≤ _ := by
      rw [integral_add (integrable_finsetSum _ (fun i _ => hE i)) hSY.abs,integral_finsetSum _ (fun i _ => hE i)]
      exact add_le_add he hroot

end StablePAM
