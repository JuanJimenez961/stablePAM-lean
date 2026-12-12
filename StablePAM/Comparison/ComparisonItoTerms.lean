import StablePAM.Comparison.ComparisonItoExpectation
import StablePAM.Comparison.ComparisonItoTest
import StablePAM.Comparison.ComparisonMarks

/-! The time-stopped linear and Taylor integrands appearing in manuscript (4.15). -/
open MeasureTheory ProbabilityTheory Set Filter Function
namespace StablePAM.SectionFour
namespace WindowItoTest
variable {T : ℝ} (V : WindowItoTest T)

noncomputable def linear (s x j : ℝ) := if s ∈ Ioc 0 T then V.vx s x * j else 0
noncomputable def correction (s x j : ℝ) := if s ∈ Ioc 0 T then
  V.v s (x+j) - V.v s x - V.vx s x * j else 0

theorem correction_eq_jumpRemainder {s : ℝ} (hs : s ∈ Ioc 0 T) (x j : ℝ) :
    V.correction s x j = jumpRemainder (V.v s) x j := by
  simp only [correction,if_pos hs,jumpRemainder,(V.deriv_x s ⟨hs.1.le,hs.2⟩ x).deriv,mul_comm]

theorem measurable_linear : Measurable fun v : ℝ × ℝ × ℝ => V.linear v.1 v.2.1 v.2.2 :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
    ((V.meas_vx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_snd.comp measurable_snd)) measurable_const

theorem measurable_correction : Measurable fun v : ℝ × ℝ × ℝ => V.correction v.1 v.2.1 v.2.2 :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
    (((V.meas_v.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).add
      (measurable_snd.comp measurable_snd)))).sub (V.meas_v.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).sub
      ((V.meas_vx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (measurable_snd.comp measurable_snd))) measurable_const

theorem bound_linear (s x j : ℝ) : ‖V.linear s x j‖ ≤ V.bound * ‖j‖ := by
  by_cases hs : s ∈ Ioc 0 T
  · simp only [linear,if_pos hs,norm_mul]
    gcongr
    exact V.bound_vx _ ⟨hs.1.le,hs.2⟩ _
  · simpa [linear,hs] using mul_nonneg V.bound_nonneg (norm_nonneg j)

theorem bound_correction (s x j : ℝ) : ‖V.correction s x j‖ ≤ (V.bound + V.bound) * ‖j‖ := by
  by_cases hs : s ∈ Ioc 0 T
  · have h' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
    have he := V.secant_mul_sub h' x (x+j)
    rw [add_sub_cancel_left] at he
    simp only [correction,if_pos hs,← he]
    calc
      _ ≤ ‖V.secant s x (x+j) * j‖ + ‖V.vx s x * j‖ := norm_sub_le _ _
      _ ≤ V.bound * ‖j‖ + V.bound * ‖j‖ := by
        simp only [norm_mul]
        gcongr
        · exact V.norm_secant h' _ _
        · exact V.bound_vx _ h' _
      _ = _ := (add_mul _ _ _).symm
  · simpa [correction,hs] using mul_nonneg (add_nonneg V.bound_nonneg V.bound_nonneg) (norm_nonneg j)

end WindowItoTest
end StablePAM.SectionFour
