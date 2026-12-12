import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrability and exact values of the terminal-time powers in the comparison estimates. -/
open MeasureTheory Set
namespace StablePAM

private lemma intervalIntegrable_time_rpow {t p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ => (t-s)^p) volume 0 t := by
  simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hp).symm.comp_sub_left t

theorem integrableOn_time_rpow {t p : ℝ} (ht : 0 < t) (hp : -1 < p) :
    IntegrableOn (fun s : ℝ => (t-s)^p) (Ioo 0 t) :=
  ((intervalIntegrable_time_rpow hp).1).mono_set Ioo_subset_Ioc_self

theorem integral_time_rpow {t p : ℝ} (ht : 0 < t) (hp : -1 < p) :
    (∫ s in Ioo 0 t, (t-s)^p) = t^(p+1)/(p+1) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^p)]
  simp only [sub_self,sub_zero]
  rw [integral_rpow (Or.inl hp),Real.zero_rpow (by linarith : p+1 ≠ 0),sub_zero]

end StablePAM
