import StablePAM.Solution.FieldConvolution
import StablePAM.Moments.KernelMoment

/-! The centered moment estimate for a cut-off field with harmonic initial
profile, including flat and point-source data. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM

attribute [local irreducible] sol
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α l c : ℝ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}

/-- A jointly measurable real version of the general cut-off profile. -/
noncomputable def profileVersion (α : ℝ) (w : ℝ → ℝ≥0∞) (l : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (c : ℝ) (q : ℝ × (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) :=
  (sol heat w l g c (finitize (intensity d α) m) q).toReal

lemma measurable_profileVersion (α : ℝ) (hw : Measurable w) (l c : ℝ) (hg : Measurable g) :
    Measurable (uncurry (profileVersion α w l g c)) :=
  (measurable_sol_kernel heat w l g measurable_heat hw hg c (finitize (intensity d α))).ennreal_toReal

lemma profileVersion_add_dirac (α : ℝ) (w : ℝ → ℝ≥0∞) (l : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) (u z m) (h : u.1 ≤ z.1) : profileVersion α w l g c u (m+Measure.dirac z)
      = profileVersion α w l g c u m := by
  obtain ⟨D,hD,he⟩ := finitize_add_dirac (intensity d α) m z
  unfold profileVersion
  rw [he]
  rcases hD with rfl | rfl
  · rw [add_zero]
  · rw [sol_add_dirac heat w l g c _ z u h]

/-- The first moment of the nonnegative integrand against the compensator. -/
theorem lintegral_profile_link (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume l g) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ ω, ∫⁻ z, link heat w l q z * sol heat w l g c (N ω) (z.1,z.2.1) ∂intensity d α ∂P =
      ENNReal.ofReal c * g q * ENNReal.ofReal (q.1-l) := by
  have hu := measurable_sol_kernel heat w l g measurable_heat hw hg.measurable c N
  have h1 := (measurable_link heat w l measurable_heat hw).comp
    (by fun_prop : Measurable (fun v : Ω × Atom (Fin d → ℝ) => (q,v.2)))
  have h2 := hu.comp (by fun_prop : Measurable (fun v : Ω × Atom (Fin d → ℝ) => ((v.2.1,v.2.2.1),v.1)))
  rw [lintegral_lintegral_swap (h1.mul h2).aemeasurable]
  have he (z : Atom (Fin d → ℝ)) : (∫⁻ ω, link heat w l q z * sol heat w l g c (N ω) (z.1,z.2.1) ∂P) =
      link heat w l q z * (1 * g (z.1,z.2.1)) := by
    have h3a := hu.comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => ((z.1,z.2.1),ω)))
    have h3 : Measurable (fun ω => sol heat w l g c (N ω) (z.1,z.2.1)) := h3a
    rw [lintegral_const_mul _ h3,one_mul]
    by_cases ht : l ≤ z.1
    · rw [lintegral_sol heat w l g hN isTransitionDensity_heat hw hg hc hm _ ht]
    · simp [link,show ¬ (l < z.1 ∧ z.1 < q.1) from fun h => ht h.1.le]
  simp_rw [he]
  unfold intensity
  rw [lintegral_link_mul heat w l g isTransitionDensity_heat hw hg q (G := fun _ => 1) measurable_const,hm]
  simp [Real.volume_Ioo]

theorem ae_compInt_profile (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume l g) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) (hf : g q ≠ ∞) :
    ∀ᵐ ω ∂P, compInt (fieldLink w l q (profileVersion α w l g c)) (intensity d α) (N ω) =
      (sol heat w l g c (N ω) q).toReal - (g q).toReal := by
  let J := fun (ω : Ω) (p : Atom (Fin d → ℝ)) =>
    link heat w l q p * sol heat w l g c (N ω) (p.1,p.2.1)
  have hU := measurable_sol_kernel heat w l g measurable_heat hw hg.measurable c N
  have h1 := (measurable_link heat w l measurable_heat hw).comp
    (by fun_prop : Measurable (fun v : Ω × Atom (Fin d → ℝ) => (q,v.2)))
  have h2 := hU.comp (by fun_prop : Measurable (fun v : Ω × Atom (Fin d → ℝ) => ((v.2.1,v.2.2.1),v.1)))
  have hJm : Measurable (uncurry J) := h1.mul h2
  have hint : (∫⁻ ω, ∫⁻ z, J ω z ∂intensity d α ∂P) ≠ ∞ := by
    rw [show (∫⁻ ω, ∫⁻ z, J ω z ∂intensity d α ∂P) = _ from lintegral_profile_link hN hw hg hc hm q]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ENNReal.ofReal_ne_top
  have hμ := ae_lt_top (hJm.lintegral_prod_right' (ν := intensity d α)) hint
  have huq : Measurable (fun ω => sol heat w l g c (N ω) q) := hU.comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
  have huf := ae_lt_top huq ((lintegral_sol heat w l g hN isTransitionDensity_heat hw hg hc hm q hq).trans_ne hf)
  filter_upwards [ae_finitize_eq hN,hμ,huf] with ω he hj hu
  have hz : Measurable (J ω) := hJm.comp (measurable_const.prodMk measurable_id)
  have hbas : Measurable (fun v : ℝ × (Fin d → ℝ) => heat (q.1-v.1) q.2 v.2 * sol heat w l g c (N ω) v) :=
    (measurable_heat_comp (by fun_prop) measurable_const measurable_snd).mul
      (measurable_sol heat w l g measurable_heat hw hg.measurable c (N ω))
  have hmark : ∫⁻ z, J ω z ∂intensity d α = ENNReal.ofReal c *
      ∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y * sol heat w l g c (N ω) (s,y) := by
    rw [← hm,← lintegral_intensity w l hw hbas q.1]
    apply lintegral_congr
    intro z
    simp [J,link,ite_mul,mul_assoc]
  have h := sol_mild heat w l g isTransitionDensity_heat hw hg (N ω) hc q hq
  rw [← hmark] at h
  have hNj : ∫⁻ z, J ω z ∂N ω ≠ ∞ := (ENNReal.add_ne_top.mp
    (h.symm.trans_ne (ENNReal.add_ne_top.mpr ⟨hu.ne,hj.ne⟩))).2
  have heG (p) : fieldLink w l q (profileVersion α w l g c) p (N ω) = (J ω p).toReal := by
    simp only [fieldLink,profileVersion,he,J,ENNReal.toReal_mul]
  unfold compInt
  simp_rw [heG]
  rw [integral_toReal hz.aemeasurable (ae_lt_top hz hNj),integral_toReal hz.aemeasurable (ae_lt_top hz hj.ne)]
  change (∫⁻ z, J ω z ∂intensity d α) < ∞ at hj
  change _ = g q + ∫⁻ z, J ω z ∂N ω at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hu.ne hj.ne,ENNReal.toReal_add hf hNj] at hreal
  linarith

lemma lintegral_fieldLink_profile_ne_top (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume l g) (hc : 0 ≤ c)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (q : ℝ × (Fin d → ℝ)) (hf : g q ≠ ∞) :
    (∫⁻ ω, ∫⁻ z, ‖fieldLink w l q (profileVersion α w l g c) z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal c * g q * ENNReal.ofReal (q.1-l))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ENNReal.ofReal_ne_top)
  rw [← lintegral_profile_link hN hw hg hc hm]
  apply lintegral_mono_ae
  filter_upwards [ae_finitize_eq hN] with ω h
  apply lintegral_mono
  intro z
  simp only [fieldLink,profileVersion,h,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

/-- The centered p-moment costs one p-th mark moment. This estimate retains
the dependence on the coupling even when the first moment of the marks is large. -/
theorem lintegral_centered_profile_rpow_le (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume l g) (hc : 0 ≤ c)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) (hf : g q ≠ ∞) :
    ∫⁻ ω, ‖(sol heat w l g c (N ω) q).toReal - (g q).toReal‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (p*(2^p/(2-p) + 2^(p+1)/(p-1))) * (∫⁻ z, w z^p ∂levyMeasure α) *
        ∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y^p * ∫⁻ ω, sol heat w l g c (N ω) (s,y)^p ∂P := by
  let F := profileVersion α w l g c
  have hF := measurable_profileVersion α hw l c hg.measurable
  have hnorm (u : ℝ × (Fin d → ℝ)) : ∀ᵐ ω ∂P, ‖F u (N ω)‖ₑ ≤ sol heat w l g c (N ω) u := by
    filter_upwards [ae_finitize_eq hN] with ω h
    simp only [F,profileVersion,h,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal_le]
  have hint := lintegral_fieldLink_profile_ne_top hN hw hg hc hm q hf
  have hbd := lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    MeasurableSet.univ (measurable_fieldLink hw l q hF) (by simp)
    (isPredictableFun_fieldLink w l q (profileVersion_add_dirac α w l g c)) hint hp hp2
  have he := ae_compInt_profile hN hw hg hc hm q hq hf
  rw [← lintegral_congr_ae (he.mono (fun ω h => congrArg (fun v : ℝ => ‖v‖ₑ^p) h)),mul_assoc]
  apply hbd.trans
  refine mul_le_mul' le_rfl ((lintegral_fieldLink_le (N := N) (P := P) (α := α) hw l q hF
    (zero_lt_one.trans hp)).trans (mul_le_mul' le_rfl ?_))
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  apply lintegral_mono
  intro y
  exact mul_le_mul' le_rfl (lintegral_mono_ae ((hnorm (s,y)).mono (fun ω h => ENNReal.rpow_le_rpow h
    (zero_lt_one.trans hp).le)))

end StablePAM
