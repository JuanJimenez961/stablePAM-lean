import StablePAM.Solution.PredictableField
import StablePAM.Solution.PicardUniqueness

/-! Uniqueness of cutoff solutions in the natural predictable sigma-field. -/
open MeasureTheory ProbabilityTheory ENNReal Set
open scoped NNReal
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α c T : ℝ} {w : ℝ → ℝ≥0∞}

/-- Compensated convolution written directly on the sample space. -/
noncomputable def sampleConvolution (N : Kernel Ω (Atom (Fin d → ℝ))) (α : ℝ) (w : ℝ → ℝ≥0∞)
    (q : ℝ × (Fin d → ℝ)) (H : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ) (ω : Ω) :=
  let f := fun z : Atom (Fin d → ℝ) => (link heat w 0 q z).toReal * H ((z.1.toNNReal,ω),z.2.1)
  (∫ z, f z ∂N ω) - ∫ z, f z ∂intensity d α

omit [IsSFiniteKernel N] in
private lemma compInt_eq_sample_of_representation (α : ℝ) (w : ℝ → ℝ≥0∞)
    (q : ℝ × (Fin d → ℝ)) {ω : Ω}
    {H : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ} {F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ}
    (h : ∀ (t : ℝ≥0) x, F (t,x) (N ω) = H ((t,ω),x)) :
    compInt (fieldLink w 0 q F) (intensity d α) (N ω) = sampleConvolution N α w q H ω := by
  have he (z : Atom (Fin d → ℝ)) : fieldLink w 0 q F z (N ω) =
      (link heat w 0 q z).toReal * H ((z.1.toNNReal,ω),z.2.1) := by
    by_cases hz : 0 ≤ z.1
    · have h' := h z.1.toNNReal z.2.1
      rw [Real.coe_toNNReal _ hz] at h'
      simp only [fieldLink,h']
    · have ht : ¬ (0 < z.1 ∧ z.1 < q.1) := fun h => hz h.1.le
      simp [fieldLink,link,ht]
  simp only [compInt,sampleConvolution,he]

/-- Uniqueness up to modification among all jointly predictable solutions
with uniformly bounded first absolute moments on the finite time horizon.
This applies to both mark cutoffs by substituting their finite first mark mass. -/
theorem ae_eq_of_predictable_cutoff_mild (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    {H J : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ}
    (hH : Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance] H)
    (hJ : Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance] J)
    {B : ℝ} (hB : 0 ≤ B)
    (hbH : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∫⁻ ω, ‖H ((t,ω),x)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (hbJ : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∫⁻ ω, ‖J ((t,ω),x)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (g : ℝ × (Fin d → ℝ) → ℝ)
    (heH : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∀ᵐ ω ∂P,
      H ((t,ω),x) = g (t,x) + sampleConvolution N α w (t,x) H ω)
    (heJ : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∀ᵐ ω ∂P,
      J ((t,ω),x) = g (t,x) + sampleConvolution N α w (t,x) J ω)
    (t : ℝ≥0) (x : Fin d → ℝ) (ht : (t:ℝ) ≤ T) : ∀ᵐ ω ∂P, H ((t,ω),x) = J ((t,ω),x) := by
  obtain ⟨F,hF,hpF,hrF⟩ := exists_configuration_field_of_predictable hN hH
  obtain ⟨G,hG,hpG,hrG⟩ := exists_configuration_field_of_predictable hN hJ
  have hbound {V : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ}
      {K : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ} (hr : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) y, V ((s:ℝ),y) (N ω) = K ((s,ω),y))
      (hb : ∀ (s : ℝ≥0) y, (s:ℝ) ≤ T → ∫⁻ ω, ‖K ((s,ω),y)‖ₑ ∂P ≤ ENNReal.ofReal B)
      (u : ℝ × (Fin d → ℝ)) (h0 : 0 ≤ u.1) (hu : u.1 ≤ T) : ∫⁻ ω, ‖V u (N ω)‖ₑ ∂P ≤ ENNReal.ofReal B := by
    apply le_trans _ (hb ⟨u.1,h0⟩ u.2 hu)
    apply lintegral_mono_ae
    filter_upwards [hr] with ω h using le_of_eq (congrArg (‖·‖ₑ) (h ⟨u.1,h0⟩ u.2))
  have heq {V : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ}
      {K : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ} (hr : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) y, V ((s:ℝ),y) (N ω) = K ((s,ω),y))
      (he : ∀ (s : ℝ≥0) y, (s:ℝ) ≤ T → ∀ᵐ ω ∂P, K ((s,ω),y) = g (s,y) + sampleConvolution N α w (s,y) K ω)
      (u : ℝ × (Fin d → ℝ)) (h0 : 0 ≤ u.1) (hu : u.1 ≤ T) :
      ∀ᵐ ω ∂P, V u (N ω) = g u + compInt (fieldLink w 0 u V) (intensity d α) (N ω) := by
    filter_upwards [hr,he ⟨u.1,h0⟩ u.2 hu] with ω h e
    rw [compInt_eq_sample_of_representation α w u h]
    exact (h ⟨u.1,h0⟩ u.2).trans e
  have he := ae_eq_of_cutoff_mild hN hw hc hm hF hG hpF hpG hB (hbound hrF hbH) (hbound hrG hbJ)
    g (heq hrF heH) (heq hrG heJ) (t,x) t.2 ht
  filter_upwards [hrF,hrG,he] with ω h1 h2 h using (h1 t x).symm.trans (h.trans (h2 t x))

end StablePAM
