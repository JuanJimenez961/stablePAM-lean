import StablePAM.Comparison.CovarianceMecke
import StablePAM.Moments.CriticalCutoffMoment

/-! Pointwise add-one covariance of the cutoff solution and moments of its spatial response. -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour
open WindowFubini
attribute [local irreducible] cutoffSol cutoffKernel cutoffM compensatedM heat sol
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t s r p : ℝ}

noncomputable def criticalFieldCost (d : ℕ) (α p t : ℝ) : ℝ :=
  4 * Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1*t)

/-- Critical-moment cost for the covariance calculation at a finite large-mark budget. -/
noncomputable def criticalFieldCostBounded (d : ℕ) (α p t Λ : ℝ) : ℝ :=
  4 * Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) Λ*t)

/-- Critical mixed moment left after integration over the inserted mark. -/
theorem lintegral_field_response_le_bounded (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlog : α*β^α*Real.log b ≤ Λ)
    (hr : 0 ≤ r) (hrs : r < s) (hst : s ≤ t) (w : Fin d → ℝ) :
    ∫⁻ ω, cutoffSol α β a b (N ω) (r,w) * (response α β a b R t s r w (N ω))^(α-1) ∂P ≤
      2 * ENNReal.ofReal (criticalFieldCostBounded d α p t Λ) := by
  let U := fun n => cutoffSol α β a b n (r,w)
  let Z := fun ω x => cutoffKernel α β a b (N ω) r w (s,x)
  let W := heatWindow (d := d) R t s
  let H := fun ω => greenWindow α β a b R t s r w (N ω)
  have hu : Measurable (fun ω => U (N ω)) :=
    measurable_cutoffSol.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((r,w),ω))
  have hz : Measurable (uncurry Z) := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a)
    (b := b) r w).comp (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((s,v.2),v.1))
  have hh : Measurable H := hz.lintegral_prod_right' (ν := W)
  let I := ∫⁻ ω, U (N ω)^α ∂P
  have hi : I ≤ ENNReal.ofReal (criticalFieldCostBounded d α p t Λ) :=
    critical_field_uniform_bounded hN hα hβ hβ1 ha ha1 hb hp hp2 hd hΛ hlog (r,w) hr (hrs.le.trans hst)
  have hx (x) : (∫⁻ ω, U (N ω)^α * Z ω x ∂P) = I * heat (s-r) x w := by
    unfold Z cutoffKernel
    apply lintegral_mul_sol (lam := volume) (ν := levyMeasure α) heat (weight β a b) r
      (fun v => heat (v.1-r) v.2 w) hN isTransitionDensity_heat (measurable_weight _ _ _)
      (isHarmonic_heat r w) (mass_nonneg hα hβ ha (ha1.trans hb)) (lintegral_weight hα hβ ha (ha1.trans hb))
      (fun n => U n^α) (hu.pow_const α) _ (s,x) hrs.le
    intro ω z h
    unfold U cutoffSol
    exact congrArg (· ^ α) (sol_add_dirac heat (weight β a b) 0 (fun _ => 1) _ (N ω) z (r,w) h.le)
  have he : (∫⁻ ω, U (N ω)^α * H ω ∂P) = I * phi (boxMeasure d R) t r w := by
    have hm : Measurable (fun v : Ω × (Fin d → ℝ) => U (N v.1)^α * Z v.1 v.2) :=
      ((hu.pow_const α).comp measurable_fst).mul hz
    have ep (ω) : U (N ω)^α * H ω = ∫⁻ x, U (N ω)^α * Z ω x ∂W :=
      (lintegral_const_mul _ (hz.comp (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (ω,x)))).symm
    simp_rw [ep]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [hx]
    have hmheat : Measurable fun x : Fin d → ℝ => heat (s-r) x w := measurable_heat.comp (by fun_prop : Measurable fun x : Fin d → ℝ => (s-r,x,w))
    rw [lintegral_const_mul _ hmheat]
    exact congrArg (I * ·) (heatWindow_semigroup R hrs hst w)
  have θ : 0 ≤ α-1 := sub_nonneg.mpr hα.le
  have hθ : α-1 ≤ 1 := by linarith
  have hsub (z : ℝ≥0∞) : z^(α-1) ≤ 1+z := by
    obtain h | h := le_total z 1
    · exact (ENNReal.rpow_le_one h θ).trans (le_add_right le_rfl)
    · exact (by simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h hθ :
        z^(α-1) ≤ z) |>.trans (le_add_left le_rfl)
  calc
    _ ≤ ∫⁻ ω, U (N ω)^α + U (N ω)^α * H ω ∂P := by
      apply lintegral_mono; intro ω
      dsimp only
      rw [response_factor,ENNReal.mul_rpow_of_nonneg _ _ θ]
      change U (N ω) * (U (N ω) ^ (α-1) * H ω ^ (α-1)) ≤ _
      rw [← mul_assoc]
      have eu : U (N ω) * U (N ω) ^ (α-1) = U (N ω)^α := by
        simpa only [ENNReal.rpow_one,show (1:ℝ)+(α-1)=α by ring] using
          (ENNReal.rpow_add_of_nonneg (x := U (N ω)) (1:ℝ) (α-1) zero_le_one θ).symm
      rw [eu,← mul_one_add]
      exact mul_le_mul' le_rfl (hsub _)
    _ = I + I * phi (boxMeasure d R) t r w := by rw [lintegral_add_left (hu.pow_const α),he]
    _ ≤ 2 * ENNReal.ofReal (criticalFieldCostBounded d α p t Λ) := by
      rw [two_mul]
      exact add_le_add hi ((mul_le_of_le_one_right' (phi_box_le_one R (hrs.trans_le hst) w)).trans hi)

/-- The mixed response estimate on the unit budget. -/
theorem lintegral_field_response_le (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (hlog : α*β^α*Real.log b ≤ 1)
    (hr : 0 ≤ r) (hrs : r < s) (hst : s ≤ t) (w : Fin d → ℝ) :
    ∫⁻ ω, cutoffSol α β a b (N ω) (r,w) * (response α β a b R t s r w (N ω))^(α-1) ∂P ≤
      2 * ENNReal.ofReal (criticalFieldCost d α p t) :=
  lintegral_field_response_le_bounded hN hα hβ hβ1 ha ha1 hb hp hp2 hd zero_le_one hlog hr hrs hst w

/-- The signed covariance formula uses the deterministic-time spatial version
after insertion and the original compensated martingale at the endpoint. -/
theorem cutoff_covariance_add_one (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t)
    (y : Fin d → ℝ) (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ ω, ((cutoffSol α β a b (N ω) (s,y)).toReal-1)*f (compensatedM α β a b R t s (N ω)) ∂P) =
      ∫ z, ∫ ω, (link heat (weight β a b) 0 (s,y) z).toReal * (cutoffSol α β a b (N ω) (z.1,z.2.1)).toReal *
        (f (cutoffM α β a b R t s (N ω + Measure.dirac z)) - f (cutoffM α β a b R t s (N ω))) ∂P ∂intensity d α := by
  let w := weight β a b
  let c := mass α β a b
  let u := profileVersion (d := d) α w 0 (fun _ => 1) c
  let G := fieldLink w 0 (s,y) u
  let H := fun n => f (cutoffM (d := d) α β a b R t s n)
  have hw := measurable_weight β a b
  have hc := mass_nonneg hα hβ ha hab
  have hm := lintegral_weight hα hβ ha hab
  have hi := lintegral_fieldLink_profile_ne_top hN hw (isHarmonic_one 0) hc hm (s,y) ENNReal.one_ne_top
  have eh := compInt_mul_observable hN (measurable_fieldLink hw 0 (s,y) (measurable_profileVersion α hw 0 c measurable_const))
    (isPredictableFun_fieldLink w 0 (s,y) (profileVersion_add_dirac α w 0 (fun _ => 1) c)) hi H
    (hf.comp (measurable_cutoffM _ _ _ _ _ _ _)) (hf.comp (measurable_cutoffM_insert _ _ _ _ _ _ _))
    (fun n => hB _)
  have ep := ae_compInt_profile hN hw (isHarmonic_one 0) hc hm (s,y) hs ENNReal.one_ne_top
  calc
    _ = ∫ ω, compInt G (intensity d α) (N ω) * H (N ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [ep,cutoffM_eq_compensated (R := R) hN hα hβ ha hab hs hst] with ω h e
      simp only [ENNReal.toReal_one] at h
      unfold cutoffSol
      exact congrArg₂ (·*·) h.symm (congrArg f e.2.2.symm)
    _ = _ := eh.trans (by
      apply integral_congr_ae; apply ae_of_all; intro z
      apply integral_congr_ae
      filter_upwards [ae_finitize_eq hN] with ω h
      simp only [fieldLink,profileVersion,h]
      unfold cutoffSol
      rfl)

end StablePAM.SectionFour
