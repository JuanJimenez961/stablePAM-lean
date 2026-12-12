import StablePAM.Blocks.PairCoefficientFactors
import Mathlib.Probability.Independence.Integration

/-! First-mean convergence of the product of three independent cutoff processes.
Each factor may use the same cutoff parameter. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
  {l : Filter I} {H : Fin 3 → Ω → S}

private theorem joint_three_means (hi : iIndepFun H P) (mH : ∀ i,Measurable (H i)) (A B C : S → ℝ≥0∞)
    (mA : Measurable A) (mB : Measurable B) (mC : Measurable C) :
    (∫⁻ ω,A (H 0 ω)*B (H 1 ω)*C (H 2 ω) ∂P) =
      (∫⁻ ω,A (H 0 ω) ∂P)*(∫⁻ ω,B (H 1 ω) ∂P)*(∫⁻ ω,C (H 2 ω) ∂P) := by
  let f := ![A,B,C]
  have mf : ∀ i : Fin 3,Measurable (f i) := by intro i; fin_cases i <;> assumption
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i ω => f i (H i ω))
    (hi.comp f mf) (fun i => (mf i).comp (mH i))
  simpa [Fin.prod_univ_three,f,mul_assoc] using h

theorem tendsto_lintegral_independent_product_error (hi : iIndepFun H P) (mH : ∀ i,Measurable (H i))
    (F : I → Fin 3 → S → ℝ) (Z : Fin 3 → S → ℝ) (mF : ∀ a i,Measurable (F a i)) (mZ : ∀ i,Measurable (Z i))
    {M : ℝ≥0∞} (hM : M≠∞) (hF : ∀ᶠ a in l,∀ i, (∫⁻ ω,‖F a i (H i ω)‖ₑ ∂P) ≤ M)
    (hZ : ∀ i,(∫⁻ ω,‖Z i (H i ω)‖ₑ ∂P) ≤ M)
    (hc : ∀ i,Tendsto (fun a => ∫⁻ ω,‖F a i (H i ω)-Z i (H i ω)‖ₑ ∂P) l (𝓝 0)) :
    Tendsto (fun a => ∫⁻ ω, ‖(∏ i,F a i (H i ω))-(∏ i,Z i (H i ω))‖ₑ ∂P) l (𝓝 0) := by
  let D := fun a i x => ‖F a i x-Z i x‖ₑ
  let U := fun a i x => ‖F a i x‖ₑ
  let V := fun i x => ‖Z i x‖ₑ
  have mD a i : Measurable (D a i) := ((mF a i).sub (mZ i)).eNorm
  have mU a i : Measurable (U a i) := (mF a i).eNorm
  have mV i : Measurable (V i) := (mZ i).eNorm
  let E := fun a i => ∫⁻ ω,D a i (H i ω) ∂P
  have hlim : Tendsto (fun a => E a 0*M*M + M*E a 1*M + M*M*E a 2) l (𝓝 0) := by
    have h0 := ENNReal.Tendsto.mul_const (b := M) (hc 0) (Or.inr hM)
    have h1 := ENNReal.Tendsto.const_mul (a := M) (hc 1) (Or.inr hM)
    have h2 := ENNReal.Tendsto.const_mul (a := M*M) (hc 2) (Or.inr (ENNReal.mul_ne_top hM hM))
    simpa only [E,D,zero_mul,mul_zero,zero_add] using ((ENNReal.Tendsto.mul_const h0 (Or.inr hM)).add (ENNReal.Tendsto.mul_const h1 (Or.inr hM))).add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hF] with a hcap
  let T := fun (A B C : S → ℝ≥0∞) ω => A (H 0 ω)*B (H 1 ω)*C (H 2 ω)
  have mT {A B C : S → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
      Measurable (T A B C) := ((hA.comp (mH 0)).mul (hB.comp (mH 1))).mul (hC.comp (mH 2))
  have e := lintegral_mono (μ := P) (g := fun ω => T (D a 0) (U a 1) (U a 2) ω + T (V 0) (D a 1) (U a 2) ω + T (V 0) (V 1) (D a 2) ω)
    (f := fun ω => ‖(∏ i,F a i (H i ω))-(∏ i,Z i (H i ω))‖ₑ) (fun ω => by
      let f := fun i => F a i (H i ω)
      let z := fun i => Z i (H i ω)
      have eq : (∏ i,f i)-(∏ i,z i)=(f 0-z 0)*f 1*f 2+z 0*(f 1-z 1)*f 2+z 0*z 1*(f 2-z 2) := by rw [Fin.prod_univ_three,Fin.prod_univ_three]; ring
      change ‖(∏ i,f i)-(∏ i,z i)‖ₑ ≤ _
      rw [eq]
      let a₁ := (f 0-z 0)*f 1*f 2
      let a₂ := z 0*(f 1-z 1)*f 2
      let a₃ := z 0*z 1*(f 2-z 2)
      have hh := (eNorm_add_le (a₁+a₂) a₃).trans (add_le_add (eNorm_add_le a₁ a₂) (le_refl ‖a₃‖ₑ))
      simpa only [a₁,a₂,a₃,eNorm_mul,f,z,T,D,U,V] using hh)
  rw [lintegral_add_left (f := fun ω => T (D a 0) (U a 1) (U a 2) ω + T (V 0) (D a 1) (U a 2) ω) ((mT (mD a 0) (mU a 1) (mU a 2)).add (mT (mV 0) (mD a 1) (mU a 2))),
    lintegral_add_left (mT (mD a 0) (mU a 1) (mU a 2))] at e
  dsimp only [T] at e
  rw [joint_three_means hi mH _ _ _ (mD a 0) (mU a 1) (mU a 2),
    joint_three_means hi mH _ _ _ (mV 0) (mD a 1) (mU a 2),joint_three_means hi mH _ _ _ (mV 0) (mV 1) (mD a 2)] at e
  apply e.trans
  exact add_le_add (add_le_add (mul_le_mul' (mul_le_mul' le_rfl (hcap 1)) (hcap 2))
    (mul_le_mul' (mul_le_mul' (hZ 0) le_rfl) (hcap 2))) (mul_le_mul' (mul_le_mul' (hZ 0) (hZ 1)) le_rfl)

end StablePAM
