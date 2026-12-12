import StablePAM.Solution.PredictableUniqueness
import StablePAM.Moments.CenteredMoments

/-! The actual finite-mass cutoff field as a predictable mild solution. -/
open MeasureTheory ProbabilityTheory ENNReal Set
open scoped NNReal
namespace StablePAM
attribute [local irreducible] sol profileVersion
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α c : ℝ} {w : ℝ → ℝ≥0∞}

theorem exists_predictable_cutoff_solution (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) :
    ∃ H : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ,
      Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance] H ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0) x, H ((t,ω),x) = (sol heat w 0 (fun _ => 1) c (N ω) (t,x)).toReal) ∧
      (∀ (t : ℝ≥0) x, ∫⁻ ω, ‖H ((t,ω),x)‖ₑ ∂P = 1) ∧
      ∀ (t : ℝ≥0) x, ∀ᵐ ω ∂P, H ((t,ω),x) = 1 + sampleConvolution N α w (t,x) H ω := by
  let F := profileVersion (d := d) α w 0 (fun _ => 1) c
  let H := fun v : (ℝ≥0 × Ω) × (Fin d → ℝ) => F (v.1.1,v.2) (strictPast v.1.1 (N v.1.2))
  have hp : Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance] H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (positiveNoiseFiltration N).predictable
    have ht : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
      apply measurable_of_Ioi
      intro b
      rw [show (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi b = Ioi b ×ˢ univ by ext z; simp]
      exact measurableSet_predictable_Ioi_prod (𝓕 := positiveNoiseFiltration N) (i := b) MeasurableSet.univ
    have htx := ((NNReal.continuous_coe.measurable.comp ht).comp
      (measurable_fst : Measurable (Prod.fst : (ℝ≥0 × Ω) × (Fin d → ℝ) → _))).prodMk measurable_snd
    have h := (measurable_profileVersion α hw 0 c (g := fun _ => 1) (d := d) measurable_const).comp
      (htx.prodMk
        ((measurable_strictPast N).comp measurable_fst))
    exact h
  have hf : ∀ᵐ ω ∂P, ∀ j, N ω (finPart (intensity d α) j) ≠ ∞ := ae_all_iff.mpr fun j =>
    (ae_count_lt_top hN (measurableSet_finPart _ _) (measure_finPart_ne_top _ _)).mono fun _ h => h.ne
  have he : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) x, H ((t,ω),x) = (sol heat w 0 (fun _ => 1) c (N ω) (t,x)).toReal := by
    filter_upwards [hf] with ω h
    intro t x
    have hs : ∀ j, strictPast t (N ω) (finPart (intensity d α) j) ≠ ∞ := fun j =>
      ne_top_of_le_ne_top (h j) (Measure.restrict_le_self _)
    unfold H F profileVersion
    dsimp only
    rw [finitize_apply_of_ne_top _ hs]
    apply congrArg ENNReal.toReal
    unfold sol
    exact congrArg (_ * ·) (tsum_congr fun n => chain_strictPast _ _ _ t (N ω) n _ le_rfl)
  refine ⟨H,hp,he,?_,?_⟩
  · intro t x
    have h := lintegral_sol heat w 0 (fun _ => 1) hN isTransitionDensity_heat hw (isHarmonic_one 0) hc hm
      ((t:ℝ),x) t.2
    have hU : Measurable (fun ω => sol heat w 0 (fun _ => 1) c (N ω) (t,x)) :=
      (measurable_sol_kernel heat w 0 (fun _ => 1) measurable_heat hw measurable_const c N).comp
        (measurable_const.prodMk measurable_id)
    apply Eq.trans _ h
    apply lintegral_congr_ae
    filter_upwards [he,ae_lt_top hU (h.trans_ne one_ne_top)] with ω e hω
    rw [e,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hω.ne]
  · intro t x
    have e := ae_compInt_profile hN hw (isHarmonic_one 0) hc hm ((t:ℝ),x) t.2 one_ne_top
    filter_upwards [he,ae_finitize_eq hN,e] with ω h hω e
    have hlink (z : Atom (Fin d → ℝ)) : fieldLink w 0 (t,x) F z (N ω) =
        (link heat w 0 (t,x) z).toReal * H ((z.1.toNNReal,ω),z.2.1) := by
      by_cases hz : 0 ≤ z.1
      · simp only [fieldLink,F,profileVersion,hω,h,Real.coe_toNNReal _ hz]
      · simp [fieldLink,link,show ¬ (0 < z.1 ∧ z.1 < (t:ℝ)) from fun h => hz h.1.le]
    have hI : compInt (fieldLink w 0 (t,x) F) (intensity d α) (N ω) = sampleConvolution N α w (t,x) H ω := by
      simp only [compInt,sampleConvolution,hlink]
    change compInt (fieldLink w 0 (t,x) F) (intensity d α) (N ω) = _ at e
    rw [hI,ENNReal.toReal_one] at e
    rw [h]
    linarith
end StablePAM
