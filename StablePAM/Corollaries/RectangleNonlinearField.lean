import StablePAM.Corollaries.RectangleWindow
import StablePAM.Auxiliary.SignedAmplitude

/-! The exact finite-band decomposition for a rectangular spatial average on the original noise. -/
open MeasureTheory ProbabilityTheory Set Function Filter ENNReal
namespace StablePAM.SectionFour
open WindowFubini
variable {d : ℕ} (l u : Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

noncomputable def rectangleNonlinearField (α β a b R t : ℝ) (q : SpaceTime d) (n : Measure (WindowAtom d)) : ℝ :=
  rectangleHeatAmplitude l u α R t q * (profileVersion α (weight β a b) 0 (fun _ => 1) (mass α β a b) q n-1)

theorem measurable_rectangleNonlinearField : Measurable (uncurry (rectangleNonlinearField l u α β a b R t)) :=
  ((measurable_rectangleHeatAmplitude l u).comp measurable_fst).mul
    ((measurable_profileVersion α (measurable_weight β a b) 0 (mass α β a b) measurable_const).sub measurable_const)

theorem rectangleNonlinearField_add_dirac (q : SpaceTime d) (x : WindowAtom d) (n : Measure (WindowAtom d)) (h : q.1 ≤ x.1) :
    rectangleNonlinearField l u α β a b R t q (n+Measure.dirac x) = rectangleNonlinearField l u α β a b R t q n := by
  simp only [rectangleNonlinearField,profileVersion_add_dirac _ _ _ _ _ _ _ _ h]

private noncomputable def rectJump (α β a b R t : ℝ) (n : Measure (WindowAtom d)) :=
  integrand (rectangleMeasure l u R) t (weight β a b) (cutoffSol α β a b n)

private theorem measurable_rectJump (N : Kernel Ω (WindowAtom d)) [IsSFiniteKernel N] :
    Measurable (fun v : Ω × WindowAtom d => rectJump l u α β a b R t (N v.1) v.2) := by
  unfold rectJump integrand
  refine Measurable.ite (measurableSet_Ioo.preimage (measurable_fst.comp measurable_snd)) ?_ measurable_const
  have hp := (phi_meas (rectangleMeasure l u R) t).comp (by fun_prop : Measurable fun v : Ω × WindowAtom d => (v.2.1,v.2.2.1))
  have hu := (measurable_cutoffSol (α := α) (β := β) (a := a) (b := b) (N := N)).comp
    (by fun_prop : Measurable fun v : Ω × WindowAtom d => ((v.2.1,v.2.2.1),v.1))
  exact ((measurable_weight β a b).comp (by fun_prop)).mul (hp.mul hu)

private theorem rectJump_expect (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ ω, ∫⁻ z, rectJump l u α β a b R t (N ω) z ∂intensity d α ∂P) ≠ ∞ := by
  rw [show (∫⁻ ω, ∫⁻ z, rectJump l u α β a b R t (N ω) z ∂intensity d α ∂P) = _ from
    mean_comp (U := fun q ω => cutoffSol α β a b (N ω) q) (rectangleMeasure l u R) (t := t) (measurable_weight β a b)
      measurable_cutoffSol (fun _ y hs => lintegral_cutoffSol hN hα hβ.le ha hab hs y),lintegral_weight hα hβ.le ha hab]
  rw [Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

private theorem rectJump_ae (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 < β)
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, let F := rectJump l u α β a b R t (N ω)
      (∫⁻ z, F z ∂N ω) < ∞ ∧ (∫⁻ z, F z ∂intensity d α) < ∞ ∧
      rectangleCutoffAverage l u α β a b R t (N ω) =
      (R^(-(d:ℝ)/α)/β) * ((∫⁻ z, F z ∂N ω).toReal-(∫⁻ z, F z ∂intensity d α).toReal) := by
  have hm := lintegral_weight hα hβ.le ha hab
  have H := averaged_of_mild (N := N) (U := fun q ω => cutoffSol α β a b (N ω) q)
    (rectangleMeasure l u R) ht (measurable_weight β a b) (hm ▸ ENNReal.ofReal_ne_top)
    measurable_cutoffSol (fun _ y hs => lintegral_cutoffSol hN hα hβ.le ha hab hs y) (fun ω x => by
      rw [hm]; exact cutoffSol_mild hα hβ.le ha hab (N ω) ht x)
  filter_upwards [H] with ω h
  exact ⟨h.1,h.2.1,congrArg (_*·) h.2.2⟩

private theorem signed_eq_rectJump (hβ : 0 < β) (ha : 0 < a) (hR : 0 < R)
    (n : Measure (WindowAtom d)) (hn : finitize (intensity d α) n = n) (z : WindowAtom d) :
    signedAmplitudeField (Ioc a b) (rectangleNonlinearField l u α β a b R t) z n =
      (R^(-(d:ℝ)/α)/β)*(rectJump l u α β a b R t n z).toReal -
      markAmplitude (rectangleHeatAmplitude l u α R t) (Ioc a b) z := by
  by_cases hs : z.1 ∈ Ioo 0 t
  · have hh : 0 < z.1 ∧ z.1 < t := hs
    by_cases hm : z.2.2 ∈ Ioc a b
    · simp only [signedAmplitudeField,signedMark,indicator_of_mem hm,rectangleNonlinearField,
        rectJump,integrand,weight,rectangleHeatAmplitude,ite_eq_left hs,ite_eq_left hh,profileVersion,hn,cutoffSol,
        markAmplitude,id_eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hβ.le (ha.le.trans hm.1.le))]
      field_simp <;> ring
    · simp only [signedAmplitudeField,signedMark,indicator_of_notMem hm,rectJump,integrand,weight,
        ite_eq_left hs,ite_eq_left hh,zero_mul,ENNReal.toReal_zero,mul_zero,markAmplitude,sub_zero]
  · have hh : ¬ (0 < z.1 ∧ z.1 < t) := hs
    simp only [signedAmplitudeField,signedMark,rectangleNonlinearField,rectangleHeatAmplitude,rectJump,integrand,
      ite_eq_right hs,ite_eq_right hh,zero_mul,markAmplitude,ENNReal.toReal_zero,mul_zero,sub_zero]
    simp

theorem rect_signed_mark_integrable (hN : SatisfiesMecke N P (intensity d α)) (hl : l ≤ u) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ ω, ∫⁻ z, ‖signedAmplitudeField (Ioc a b) (rectangleNonlinearField l u α β a b R t) z (N ω)‖ₑ
      ∂intensity d α ∂P) ≠ ∞ := by
  let J := fun (v : Ω × WindowAtom d) => rectJump l u α β a b R t (N v.1) v.2
  let D := markAmplitude (rectangleHeatAmplitude l u α R t) (Ioc a b)
  let μ := intensity d α
  let k := R^(-(d:ℝ)/α)/β
  have hm : Measurable J := measurable_rectJump l u N
  have hJ : Integrable (fun v => (J v).toReal) (P.prod μ) := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (by rw [lintegral_prod _ hm.aemeasurable]; exact rectJump_expect l u hN hα hβ ha hab)
  have hD : Integrable D μ := integrable_markAmplitude (integrable_rectangleHeat l u hl hR ht) (integrable_mark_band hα ha)
  have H := ((hJ.const_mul k).sub (hD.comp_snd P)).congr (g := fun v => signedAmplitudeField (Ioc a b)
    (rectangleNonlinearField l u α β a b R t) v.2 (N v.1)) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_finitize_eq hN)] with v hv
      exact (signed_eq_rectJump l u hβ ha hR _ hv _).symm)
  rw [←lintegral_prod _ H.1.eNorm]
  exact H.2.ne

attribute [local irreducible] rectJump rectangleHeatAmplitude rectangleNonlinearField rectangleCutoffAverage

theorem rect_signed_mark_identity (hN : SatisfiesMecke N P (intensity d α)) (hl : l ≤ u) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, compInt (signedAmplitudeField (Ioc a b) (rectangleNonlinearField l u α β a b R t)) (intensity d α) (N ω) =
      rectangleCutoffAverage l u α β a b R t (N ω)-detMarkIntegral α (rectangleHeatAmplitude l u α R t) (Ioc a b) (N ω) := by
  let D := markAmplitude (rectangleHeatAmplitude l u α R t) (Ioc a b)
  let k := R^(-(d:ℝ)/α)/β
  have hD : Integrable D (intensity d α) := integrable_markAmplitude (integrable_rectangleHeat l u hl hR ht) (integrable_mark_band hα ha)
  have hm : Measurable D := measurable_markAmplitude (measurable_rectangleHeatAmplitude l u) measurableSet_Ioc
  filter_upwards [ae_finitize_eq hN,rectJump_ae l u (R := R) hN hα hβ ha hab ht,ae_integrable_deterministic hN hm hD] with ω hfin H hi
  let J := rectJump l u α β a b R t (N ω)
  have hJ : Measurable J := (measurable_rectJump l u (α := α) (β := β) (a := a) (b := b) (R := R) (t := t) N).comp (measurable_const.prodMk measurable_id : Measurable fun z : WindowAtom d => (ω,z))
  have he (ν : Measure (WindowAtom d)) (hj : (∫⁻ z, J z ∂ν) < ∞) (hd : Integrable D ν) :
      (∫ z, signedAmplitudeField (Ioc a b) (rectangleNonlinearField l u α β a b R t) z (N ω) ∂ν) =
      k*(∫⁻ z, J z ∂ν).toReal - ∫ z,D z ∂ν := by
    simp_rw [signed_eq_rectJump l u hβ ha hR (N ω) hfin]
    rw [integral_sub ((integrable_toReal_of_lintegral_ne_top hJ.aemeasurable hj.ne).const_mul k) hd,
      integral_const_mul,integral_toReal hJ.aemeasurable (ae_lt_top hJ hj.ne)]
  unfold compInt detMarkIntegral; unfold compInt
  rw [he _ H.1 hi, he _ H.2.1 hD,H.2.2]
  dsimp only [k,D,J]; ring

end StablePAM.SectionFour
