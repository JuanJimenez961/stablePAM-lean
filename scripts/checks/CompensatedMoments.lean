import StablePAM.Noise.CompensatedCompletion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A regression case for (A.2) and (A.3) outside the domain of the pathwise
integral. On (1,∞), the deterministic integrand 1/s is in every Lᵖ for p > 1
and has infinite first moment. -/

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
open StablePAM StablePAM.CompensatedCompletion

namespace CompensatedMomentCheck

private noncomputable def intensity : Measure (Atom Unit) :=
  (volume.restrict (Ioi (1:ℝ))).prod (Measure.dirac ((),(0:ℝ)))

private instance : SigmaFinite intensity := by unfold intensity; infer_instance

private noncomputable def field (z : Atom Unit) (_ : Measure (Atom Unit)) : ℝ := z.1⁻¹

private lemma time_moment {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ z, ‖z.1⁻¹‖ₑ ^ p ∂intensity) = ∫⁻ s in Ioi (1:ℝ), ‖s ^ (-p)‖ₑ := by
  unfold intensity
  rw [lintegral_prod (fun z : Atom Unit => ‖z.1⁻¹‖ₑ ^ p) (measurable_fst.inv.eNorm.pow_const p).aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  change ‖s⁻¹‖ₑ ^ p = ‖s ^ (-p)‖ₑ
  rw [Real.eNorm_eq_ofReal (inv_pos.mpr hs0).le, Real.eNorm_eq_ofReal (Real.rpow_nonneg hs0.le _),
    Real.rpow_neg hs0.le,← Real.inv_rpow hs0.le]
  exact ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hs0.le) hp

private lemma finite_moment {p : ℝ} (hp : 1 < p) :
    (∫⁻ z : Atom Unit, ‖z.1⁻¹‖ₑ ^ p ∂intensity) ≠ ∞ := by
  rw [time_moment (zero_lt_one.trans hp).le]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one).2.ne

private lemma infinite_first_moment : (∫⁻ z : Atom Unit, ‖z.1⁻¹‖ₑ ∂intensity) = ∞ := by
  have h := time_moment (zero_le_one : (0:ℝ) ≤ 1)
  simp only [ENNReal.rpow_one,Real.rpow_neg_one] at h
  rw [h]
  by_contra hn
  exact not_integrableOn_Ioi_inv (a := 1) ⟨measurable_id.inv.aestronglyMeasurable, lt_top_iff_ne_top.mpr hn⟩

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Unit)} [IsSFiniteKernel N] (hN : MeckeOn univ N P intensity)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ∫⁻ z, ‖field z (N ω)‖ₑ ∂intensity ∂P) = ∞ ∧
    ∃ J K : Ω → ℝ, IsCompensatedLpIntegral N P intensity 2 field J ∧
      IsCompensatedLpIntegral N P intensity p field K ∧ J =ᵐ[P] K := by
  have hm : Measurable (uncurry field) := (measurable_fst.comp measurable_fst).inv
  have hpred : IsPredictableFun field := fun _ _ _ _ => rfl
  obtain ⟨J,hJ,_⟩ := exists_isometry hN hm hpred (by
    simpa only [field,lintegral_const,measure_univ,mul_one,ENNReal.rpow_two] using finite_moment (by norm_num : (1:ℝ) < 2))
  obtain ⟨K,hK,_⟩ := exists_moment_bound hN hm hpred hp hp2 (by
    simpa only [field,lintegral_const,measure_univ,mul_one] using finite_moment hp)
  exact ⟨by simp [field,infinite_first_moment], J,K,hJ,hK,hJ.ae_unique (by norm_num) (zero_lt_one.trans hp) hK⟩

end CompensatedMomentCheck
