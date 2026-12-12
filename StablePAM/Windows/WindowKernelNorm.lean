import StablePAM.Comparison.ComparisonCutoffDefs

/-! Spatial integrals of the deterministic window kernel for the stochastic integral and cutoff errors. -/
open MeasureTheory Set
open scoped ENNReal
namespace StablePAM.SectionFour
open WindowFubini

theorem lintegral_comparisonKappa {d : ℕ} {α R t s : ℝ} (hR : 0 < R) (hs : s < t) :
    (∫⁻ y, ENNReal.ofReal (comparisonKappa d α R t (s,y))) =
    ENNReal.ofReal (R^(-(d:ℝ)/α)*(2*R)^d) := by
  let k := R^(-(d:ℝ)/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hm : (∫⁻ y, phi (boxMeasure d R) t s y) = boxMeasure d R univ := by
    have h := heatWindow_mass (d := d) R hs.le
    rwa [heatWindow,ite_eq_right hs.ne,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hbox : boxMeasure d R univ = ENNReal.ofReal ((2*R)^d) := by
    simp only [boxMeasure,Measure.restrict_apply_univ,Real.volume_Icc_pi,show R - -R = 2*R by ring,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow (show 0 ≤ 2*R by positivity)]
  have e (y : Fin d → ℝ) : ENNReal.ofReal (comparisonKappa d α R t (s,y)) =
      ENNReal.ofReal k * phi (boxMeasure d R) t s y :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((phi_box_le_one R hs y).trans_lt ENNReal.one_lt_top).ne)
  simp_rw [e,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hm,hbox,← ENNReal.ofReal_mul hk]
  rfl

theorem lintegral_comparisonKappa_power_le {d : ℕ} {α R t s p : ℝ} (hR : 0 < R) (hs : s < t) (hp : 1 ≤ p) :
    (∫⁻ y, ENNReal.ofReal ((comparisonKappa d α R t (s,y))^p)) ≤
    ENNReal.ofReal ((R^(-(d:ℝ)/α))^(p-1)*(R^(-(d:ℝ)/α)*(2*R)^d)) := by
  let k := R^(-(d:ℝ)/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hk _),← lintegral_comparisonKappa (α := α) (t := t) hR hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  let v := comparisonKappa d α R t (s,y)
  have hv : 0 ≤ v := comparisonKappa_nonneg .. 
  have hvk : v ≤ k := by
    unfold v comparisonKappa
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hk]
    exact mul_le_of_le_one_right hk (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (phi_box_le_one R hs y))
  change ENNReal.ofReal (v^p) ≤ ENNReal.ofReal (k^(p-1))*ENNReal.ofReal v
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk _)]
  apply ENNReal.ofReal_le_ofReal
  change v^p ≤ k^(p-1)*v
  calc
    _ = v^(p-1)*v := by
      simpa only [sub_add_cancel,Real.rpow_one] using Real.rpow_add_of_nonneg hv (sub_nonneg.mpr hp) (zero_le_one : (0:ℝ) ≤ 1)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv hvk (sub_nonneg.mpr hp)) hv

end StablePAM.SectionFour
