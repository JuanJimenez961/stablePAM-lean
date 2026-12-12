import StablePAM.Blocks.BoundedBudgetDilation
import StablePAM.Blocks.WindowUniformTail

/-! The signed first-moment lower bound and uniform tails at every fixed finite critical budget. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace StablePAM.SectionFour

theorem bounded_budget_window_moments {d : ℕ} {α t A q : ℝ} (hd : 1≤d) (hα : 1<α) (hα2 : α<2)
    (hda : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hA : 0<A) (hq : 1<q) (hqa : q<α) :
    ∃ c C R₀ : ℝ, 0<c ∧ 0<C ∧ Real.exp 1 ≤ R₀ ∧
    ∀ {β R : ℝ}, 0<β → β≤1 → R₀≤R → comparisonRate α β R≤A →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
    c*comparisonRate α β R-C*R^(-(1:ℝ)/2) ≤
      (∫ x, |x| ∂fullWindowLaw N P α β R t) - ∫ x, |x| ∂sharpBoxLaw d α t (standardStableLaw α hα hα2) ∧
    ∀ K : ℝ, 0<K → (∫ x, absoluteExcess K x ∂fullWindowLaw N P α β R t) ≤ C*(K^(1-q)+R⁻¹) := by
  obtain ⟨c,C,R₀,hc,hC,hR,H⟩ := window_absMoment_and_wasserstein_bounded hd hα hα2 hda ht hA.le
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec hα2 hda
  obtain ⟨U,hU,HU⟩ := fullWindowLaw_absoluteExcess_bounded hα hp hp2 hpd hq hqa ht hA.le
  let B := (2:ℝ)^(d+1)*α*t/(α-1)
  have hB : 0≤B := by dsimp [B]; positivity [zero_lt_one.trans hα, sub_pos.mpr hα]
  let D := max C (max (U^q) B)
  refine ⟨c,D,R₀,hc,hC.trans_le (le_max_left ..),hR,?_⟩
  intro β R hβ hβ1 hR₀ Hβ Ω _ P _ N _ hN
  have hR₁ : 1≤R := (Real.one_le_exp (by norm_num : 0≤(1:ℝ))).trans (hR.trans hR₀)
  have hr := zero_lt_one.trans_le hR₁
  constructor
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left C _) (Real.rpow_nonneg hr.le _)) _).trans
      (H hβ hβ1 hR₀ Hβ hN).1
  · intro K hK
    apply (HU hβ hβ1 hR₁ hK Hβ hN).trans
    rw [mul_add, mul_comm D (K^(1-q))]
    exact add_le_add (mul_le_mul_of_nonneg_left ((le_max_left _ B).trans (le_max_right C _)) (Real.rpow_nonneg hK.le _))
      (mul_le_mul_of_nonneg_right ((le_max_right (U^q) B).trans (le_max_right C _)) (inv_nonneg.mpr hr.le))

end StablePAM.SectionFour
