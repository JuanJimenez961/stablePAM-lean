import StablePAM.Comparison.ComparisonItoMarks
import StablePAM.Noise.WindowStableAmplitude
import StablePAM.Noise.DeterministicStableLimit

/-! The predictable amplitude of the same-noise nonlinear remainder in (3.1). -/
open MeasureTheory ProbabilityTheory Set Function Filter ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

noncomputable def nonlinearWindowField (d : ℕ) (α β a b R t : ℝ)
    (q : SpaceTime d) (n : Measure (WindowAtom d)) : ℝ :=
  heatStableAmplitude d α R t q *
    (profileVersion α (weight β a b) 0 (fun _ => 1) (mass α β a b) q n - 1)

theorem measurable_nonlinearWindowField :
    Measurable (uncurry (nonlinearWindowField d α β a b R t)) :=
  (measurable_heatStableAmplitude.comp measurable_fst).mul
    ((measurable_profileVersion α (measurable_weight β a b) 0 (mass α β a b) measurable_const).sub measurable_const)

theorem nonlinearWindowField_add_dirac (q : SpaceTime d) (p : WindowAtom d) (n : Measure (WindowAtom d))
    (h : q.1 ≤ p.1) : nonlinearWindowField d α β a b R t q (n+Measure.dirac p) =
      nonlinearWindowField d α β a b R t q n := by
  simp only [nonlinearWindowField,profileVersion_add_dirac _ _ _ _ _ _ _ _ h]

noncomputable def nonlinearWindowMark (d : ℕ) (α β a b R t : ℝ)
    (z : WindowAtom d) (n : Measure (WindowAtom d)) :=
  (Ioc a b).indicator (fun w => nonlinearWindowField d α β a b R t (z.1,z.2.1) n * w) z.2.2

theorem measurable_nonlinearWindowMark : Measurable (uncurry (nonlinearWindowMark d α β a b R t)) := by
  let f := uncurry (nonlinearWindowField d α β a b R t)
  let pr := fun z : WindowAtom d × Measure (WindowAtom d) => ((z.1.1,z.1.2.1),z.2)
  have hf : Measurable (fun z => f (pr z)) := measurable_nonlinearWindowField.comp (by dsimp [pr]; fun_prop)
  have hw : Measurable (fun z : WindowAtom d × Measure (WindowAtom d) => z.1.2.2) := by fun_prop
  have h := (hf.mul hw).indicator (hw (measurableSet_Ioc (a := a) (b := b)))
  convert h using 1
  ext z
  by_cases hz : z.1.2.2 ∈ Ioc a b <;> simp [uncurry,nonlinearWindowMark,indicator,hz,f,pr]

private theorem nonlinearWindowMark_eq (hβ : 0 < β) (ha : 0 ≤ a) (hR : 0 < R)
    (n : Measure (WindowAtom d)) (hn : finitize (intensity d α) n = n) (z : WindowAtom d) (hz : z.1 ≠ t) :
    nonlinearWindowMark d α β a b R t z n = windowJump α β a b R t n z -
      markAmplitude (heatStableAmplitude d α R t) (Ioc a b) z := by
  by_cases hs : z.1 ∈ Ioo 0 t
  · rw [windowJump_on_slab hβ ha hR n z hs]
    by_cases hm : z.2.2 ∈ Ioc a b
    · simp only [nonlinearWindowMark,nonlinearWindowField,heatStableAmplitude,ite_eq_left hs,
        profileVersion,hn,cutoffSol,markAmplitude,indicator_of_mem hm,id_eq]
      ring
    · simp only [nonlinearWindowMark,markAmplitude,indicator_of_notMem hm,mul_zero,sub_zero]
  · have hz' : z.1 ∉ Ioc 0 t := fun h => hs ⟨h.1,lt_of_le_of_ne h.2 hz⟩
    simp only [nonlinearWindowMark,nonlinearWindowField,heatStableAmplitude,ite_eq_right hs,zero_mul,
      markAmplitude,windowJump,stoppedWeight,ite_eq_right hz',ENNReal.toReal_zero,mul_zero,sub_zero]
    simp

private theorem timePrimitive_window_terminal (n ν : Measure (WindowAtom d)) :
    timePrimitive Prod.fst ν (windowJump α β a b R t n) t = ∫ z, windowJump α β a b R t n z ∂ν := by
  unfold timePrimitive
  rw [← integral_indicator (measurable_fst measurableSet_Iic)]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z.1 ≤ t
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Iic t from hz)]
    simp [windowJump,stoppedWeight,show z.1 ∉ Ioc 0 t from fun h => hz h.2]

private lemma integrable_heatBand (hα : 1 < α) (ha : 0 < a) (hR : 0 < R) :
    Integrable (markAmplitude (heatStableAmplitude d α R t) (Ioc a b)) (intensity d α) :=
  integrable_markAmplitude (by simpa only [Real.rpow_one] using
    integrable_heatStableAmplitude_rpow (d := d) (α := α) (t := t) hR (p := 1) le_rfl)
    (integrable_mark_band hα ha)

theorem nonlinearWindowMark_integrable (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 ≤ t) :
    (∫⁻ ω, ∫⁻ z, ‖nonlinearWindowMark d α β a b R t z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
  let μ := intensity d α
  let J := fun (v : Ω × WindowAtom d) => windowJump α β a b R t (N v.1) v.2
  let D := markAmplitude (heatStableAmplitude d α R t) (Ioc a b)
  have hJ : Integrable J (P.prod μ) := (windowJump_envelopes (R := R) hN hα hβ.le ha hab ht).1
  have hD : Integrable D μ := integrable_heatBand hα ha hR
  have ht0 : ∀ᵐ z ∂μ, z.1 ≠ t := ae_iff.mpr (by simpa [μ] using time_slice_null (d := d) α t)
  have h := (hJ.sub (hD.comp_snd P)).congr (g := fun v => nonlinearWindowMark d α β a b R t v.2 (N v.1)) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_finitize_eq hN),
      Measure.quasiMeasurePreserving_snd.tendsto_ae ht0] with v hfin htime
    exact (nonlinearWindowMark_eq hβ ha.le hR (N v.1) hfin v.2 htime).symm)
  rw [←lintegral_prod _ h.1.eNorm]
  exact h.2.ne

theorem ae_nonlinearWindowMark_eq_difference (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, compInt (nonlinearWindowMark d α β a b R t) (intensity d α) (N ω) =
      compensatedM α β a b R t t (N ω) - detMarkIntegral α (heatStableAmplitude d α R t) (Ioc a b) (N ω) := by
  let μ := intensity d α
  let D := markAmplitude (heatStableAmplitude d α R t) (Ioc a b)
  have hD : Integrable D μ := integrable_heatBand hα ha hR
  have hm : Measurable D := measurable_markAmplitude measurable_heatStableAmplitude measurableSet_Ioc
  filter_upwards [ae_finitize_eq hN, ae_compensatedM_primitives (R := R) hN hα hβ.le ha hab ht,
    ae_noise_time_slice_zero hN t, ae_integrable_deterministic hN hm hD] with ω hfin H htime hd
  let J := windowJump α β a b R t (N ω)
  have he (ν : Measure (WindowAtom d)) (hz : ν {z | z.1=t} = 0) (hj : Integrable J ν) (hi : Integrable D ν) :
      (∫ z, nonlinearWindowMark d α β a b R t z (N ω) ∂ν) = (∫ z,J z ∂ν) - ∫ z,D z ∂ν := by
    rw [←integral_sub hj hi]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ z ∂ν, z.1 ≠ t from ae_iff.mpr (by simpa using hz)] with z h
    exact nonlinearWindowMark_eq hβ ha.le hR (N ω) hfin z h
  have HX := H.2.2.1 t
  simp only [min_self,timePrimitive_window_terminal] at HX
  unfold detMarkIntegral compInt
  rw [he _ htime H.1 hd,he _ (time_slice_null α t) H.2.1 hD,HX]
  dsimp [D,J,μ]
  ring

end StablePAM.SectionFour
