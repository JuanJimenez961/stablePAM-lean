import StablePAM.Moments.KernelMoment
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Absolute L¹ convergence of the exponential regrouping in Lemma 2.5. -/
open MeasureTheory Finset
namespace StablePAM

private lemma hasSum_exp_terms (b : ℝ) :
    HasSum (fun k : ℕ => b^k / k.factorial) (Real.exp b) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- The signed coefficients obtained by expanding the exponential compensator of
a positive large-mark series. The index pair counts compensator and atom factors. -/
noncomputable def compensatedCoefficient {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) (U : ℕ → Lp ℝ 1 P) (n : ℕ) : Lp ℝ 1 P :=
  ∑ ij ∈ antidiagonal n, ((-b)^ij.1 / ij.1.factorial : ℝ) • U ij.2

/-- The factorial first-moment majorant for the positive coefficients implies
absolute summability and gives the L¹ sum of the compensated coefficients. -/
theorem hasSum_compensatedCoefficient {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : ℝ} (hb : 0 ≤ b) (U : ℕ → Lp ℝ 1 P) (hU : ∀ n, ‖U n‖ ≤ b^n / n.factorial) :
    Summable (fun n => ‖compensatedCoefficient b U n‖) ∧
    HasSum (compensatedCoefficient b U) (Real.exp (-b) • ∑' k, U k) := by
  let f := fun j : ℕ => (-b)^j / j.factorial
  have hf : HasSum f (Real.exp (-b)) := hasSum_exp_terms _
  have hfabs : Summable fun j => ‖f j‖ := by
    simpa [f,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg hb] using (hasSum_exp_terms b).summable
  have hu := Summable.of_nonneg_of_le (fun n => norm_nonneg (U n)) hU (hasSum_exp_terms b).summable
  have hd : Summable fun ij : ℕ × ℕ => ‖f ij.1 • U ij.2‖ := by
    simpa only [norm_smul] using hfabs.mul_of_nonneg hu (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let V := fun ij : ℕ × ℕ => f ij.1 • U ij.2
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hV := hf.smul hu.of_norm.hasSum hd.of_norm
  have hσ : HasSum (fun x => V (e x)) (Real.exp (-b) • ∑' k, U k) := e.hasSum_iff.mpr hV
  have habs : Summable (fun x => ‖V (e x)‖) := e.summable_iff.mpr hd
  have hmajor : Summable (fun n => ∑ ij ∈ antidiagonal n, ‖V ij‖) := by
    conv => enter [1, n]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    exact habs.sigma' fun n => (hasSum_fintype _).summable
  refine ⟨Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_sum_le _ _) hmajor,?_⟩
  have h := hσ.sigma (fun n => hasSum_fintype (fun ij : antidiagonal n => V ij.val))
  have he (n : ℕ) : (∑ ij : antidiagonal n, V ij.val) = compensatedCoefficient b U n := by
    exact Finset.sum_finset_coe _ _
  simpa only [he] using h

end StablePAM
