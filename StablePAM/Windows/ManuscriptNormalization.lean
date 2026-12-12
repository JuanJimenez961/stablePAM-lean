import StablePAM.Windows.QuantitativeSufficiency

/-! The normalized cube average and noise integral in the notation of Theorems 1.2 and 3.5. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α β R t : ℝ}

/-- Multiplying a deterministic amplitude commutes with compensation on the original noise. -/
theorem detMarkIntegral_const_mul (c : ℝ) (g : SpaceTime d → ℝ) (I : Set ℝ)
    (n : Measure (Atom (Fin d → ℝ))) :
    detMarkIntegral α (fun q => c * g q) I n = c * detMarkIntegral α g I n := by
  simp only [detMarkIntegral, compInt, markAmplitude, mul_assoc, integral_const_mul, mul_sub]

theorem IsDetStableIntegral.const_mul {g : SpaceTime d → ℝ} {X : Ω → ℝ}
    (hX : IsDetStableIntegral N P α g X) (c : ℝ) :
    IsDetStableIntegral N P α (fun q => c * g q) (fun ω => c * X ω) := by
  refine ⟨measurable_const.mul hX.measurable, hX.integrable.const_mul c, ?_⟩
  have h := (ENNReal.continuous_const_mul (show ‖c‖ₑ ≠ ∞ by finiteness)).continuousAt.tendsto.comp hX.cutoff_l1
  rw [mul_zero] at h
  apply h.congr
  intro a
  simp only [Function.comp_apply]
  rw [← eLpNorm_const_smul]
  simp only [detMarkIntegral_const_mul, ← mul_sub]
  rfl

namespace SectionFour
open WindowFubini
/-- The manuscript's unnormalized integrand for ξ((0,t) × Q_R). -/
noncomputable def rawCubeAmplitude (d : ℕ) (R t : ℝ) : SpaceTime d → ℝ :=
  ((Ioo 0 t) ×ˢ (Icc (fun _ => -R) (fun _ => R))).indicator (fun _ => 1)

theorem sharpStableAmplitude_eq_const_mul_rawCube :
    sharpStableAmplitude d α R t = fun q => R ^ (-(d:ℝ)/α) * rawCubeAmplitude d R t q := by
  funext q
  by_cases h : q ∈ (Ioo 0 t) ×ˢ (Icc (fun _ => -R) (fun _ => R)) <;>
    simp [sharpStableAmplitude,rawCubeAmplitude,h]

variable [IsProbabilityMeasure P] [IsSFiniteKernel N]

theorem fullWindowAverage_eq_centered_integral_ae (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    (fun ω => fullWindowAverage α β R t (N ω)) =ᵐ[P]
      (fun ω => R^(-(d:ℝ)/α)/β * ∫ x, uStar α β (N ω) (t,x)-1 ∂boxMeasure d R) := by
  let U := fun v : (Fin d → ℝ) × Ω => uStar α β (N v.2) (t,v.1)
  have hm : Measurable U :=
    (measurable_uStar α β).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))
  have hi : Integrable U ((boxMeasure d R).prod P) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ v, ‖U v‖ₑ ∂(boxMeasure d R).prod P) < ∞
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    simp only [U,Real.eNorm_eq_ofReal (uStar_nonneg _ _ _ _),lintegral_uStar_eq hN ha ha2 hda hβ _ _ ht]
    simp
  filter_upwards [hi.prod_left_ae] with ω hω
  rw [fullWindowAverage,integral_sub hω (integrable_const (1:ℝ)),integral_const]
  simp [U]

/-- Same-noise quantitative sufficiency with the scalar outside ξ and centering inside
the spatial integral, for any realization of the unnormalized noise random variable. -/
theorem same_noise_quantitative_raw_cube (hd : 1 ≤ d) {p : ℝ}
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β R : ℝ}, 0 < β → β ≤ 1 → Real.exp 1 ≤ R →
      α*sufficiencyCutoffExponent d α*(β^α*Real.log R) ≤ 1 →
      ∀ {X : Ω → ℝ}, IsDetStableIntegral N P α (rawCubeAmplitude d R t) X →
      (∫ ω, |R^(-(d:ℝ)/α)/β * (∫ y, uStar α β (N ω) (t,y)-1 ∂boxMeasure d R) -
         R^(-(d:ℝ)/α)*X ω| ∂P) ≤ C*((β^α*Real.log R)^(1/α)+R^(-1/α)) := by
  obtain ⟨C,hC,H⟩ := same_noise_quantitative_sufficiency hd ha hp hp2 hpd ht
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N _ hN β R hβ hβ1 hR hbudget X hX
  have hZ := hX.const_mul (R ^ (-(d:ℝ)/α))
  rw [← sharpStableAmplitude_eq_const_mul_rawCube] at hZ
  have hda : (d:ℝ)*(α-1)/2 < 1 := by nlinarith only [hpd,mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) (sub_nonneg.mpr hp.le)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (H hN hβ hβ1 hR hbudget hZ)
  filter_upwards [fullWindowAverage_eq_centered_integral_ae (R := R) hN ha (hp.trans hp2) hda hβ.le ht.le] with ω he
  rw [he]

end SectionFour
end StablePAM
