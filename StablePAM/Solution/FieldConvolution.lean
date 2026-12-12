import StablePAM.Solution.MildCut

/-! Moment inequalities for a compensated heat convolution with a real-valued
configuration field. The starting time, mark band and field are parameters. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
variable {d : ℕ}

/-- Integrand in the compensated heat convolution of a field. -/
noncomputable def fieldLink (w : ℝ → ℝ≥0∞) (l : ℝ) (q : (ℝ × (Fin d → ℝ)))
    (F : (ℝ × (Fin d → ℝ)) → (Measure (Atom (Fin d → ℝ))) → ℝ) (z : Atom (Fin d → ℝ)) (m : (Measure (Atom (Fin d → ℝ)))) : ℝ :=
  (link heat w l q z).toReal * F (z.1,z.2.1) m

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {w : ℝ → ℝ≥0∞} {F : (ℝ × (Fin d → ℝ)) → (Measure (Atom (Fin d → ℝ))) → ℝ} {α : ℝ}

lemma measurable_fieldLink (hw : Measurable w) (l : ℝ) (q : (ℝ × (Fin d → ℝ))) (hF : Measurable (uncurry F)) :
    Measurable (uncurry (fieldLink w l q F)) := by
  have h := (measurable_link heat w l measurable_heat hw).comp
    (by fun_prop : Measurable (fun v : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) => (q,v.1)))
  have h' := hF.comp (by fun_prop : Measurable fun v : Atom (Fin d → ℝ) × (Measure (Atom (Fin d → ℝ))) => ((v.1.1,v.1.2.1),v.2))
  exact h.ennreal_toReal.mul h'

/-- Mecke predictability of the stochastic convolution integrand. -/
lemma isPredictableFun_fieldLink (w : ℝ → ℝ≥0∞) (l : ℝ) (q : (ℝ × (Fin d → ℝ)))
    (hF : ∀ u z m, u.1 ≤ z.1 → F u (m + Measure.dirac z) = F u m) :
    IsPredictableFun (fieldLink w l q F) :=
  fun z v m h => congrArg (_ * ·) (hF (z.1,z.2.1) v m h)

omit [IsSFiniteKernel N] in
/-- The p-energy of one heat convolution separates into a mark moment and a
space-time convolution of pointwise field moments. -/
theorem lintegral_fieldLink_le (hw : Measurable w) (l : ℝ) (q : (ℝ × (Fin d → ℝ))) (hF : Measurable (uncurry F))
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ∫⁻ z, ‖fieldLink w l q F z (N ω)‖ₑ ^ p ∂(intensity d α) ∂P ≤
      (∫⁻ z, w z ^ p ∂levyMeasure α) *
        ∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p * ∫⁻ ω, ‖F (s,y) (N ω)‖ₑ ^ p ∂P := by
  have hFm : Measurable (fun v : (ℝ × (Fin d → ℝ)) × Ω => F v.1 (N v.2)) :=
    hF.comp (measurable_fst.prodMk (N.measurable.comp measurable_snd))
  have hG := ((measurable_comp_kernel (N := N) (measurable_fieldLink hw l q hF)).comp
    measurable_swap).eNorm.pow_const p
  rw [lintegral_lintegral_swap hG.aemeasurable]
  let D := fun u : (ℝ × (Fin d → ℝ)) => ∫⁻ ω, ‖F u (N ω)‖ₑ ^ p ∂P
  have hm : Measurable D := (hFm.eNorm.pow_const p).lintegral_prod_right'
  let K := fun u : (ℝ × (Fin d → ℝ)) => heat (q.1-u.1) q.2 u.2 ^ p * D u
  have hK : Measurable K := ((measurable_heat_comp (f := fun u : (ℝ × (Fin d → ℝ)) => q.1-u.1)
    (g := fun _ => q.2) (h := Prod.snd) (by fun_prop) measurable_const measurable_snd).pow_const p).mul hm
  apply le_trans _ (le_of_eq (lintegral_intensity (ν := levyMeasure α) (fun z => w z^p) l
    (hw.pow_const p) hK q.1))
  apply lintegral_mono
  intro z
  have hsec : Measurable (fun ω => ‖F (z.1,z.2.1) (N ω)‖ₑ ^ p) :=
    (hFm.eNorm.pow_const p).comp (measurable_const.prodMk measurable_id)
  simp only [fieldLink,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hp.le,lintegral_const_mul _ hsec]
  by_cases ht : l < z.1 ∧ z.1 < q.1
  · rw [ite_eq_left ht,link_of_mem heat w l ht,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    apply le_trans (mul_le_mul' (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le) le_rfl)
    simp only [K,D,ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_assoc,le_refl]
  · simp [link,ht,ENNReal.zero_rpow_of_pos hp]

end StablePAM
