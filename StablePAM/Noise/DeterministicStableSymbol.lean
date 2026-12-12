import StablePAM.Noise.DeterministicMarks
import StablePAM.Noise.StableAbsoluteSymbol

/-! The characteristic exponent for a deterministic space-time amplitude. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {α : ℝ}

noncomputable abbrev scaledCompensatedWave (u z : ℝ) : ℂ := compensatedWave (u*z)

theorem continuous_scaledCompensatedWave (u : ℝ) : Continuous (scaledCompensatedWave u) := by unfold scaledCompensatedWave compensatedWave; fun_prop
@[simp] theorem scaledCompensatedWave_zero (u : ℝ) : scaledCompensatedWave u 0 = 0 := by simp [scaledCompensatedWave,compensatedWave]

private lemma wave_slices {g : SpaceTime d → ℝ} (hg : ∀ q, 0 ≤ g q) (ha : 1 < α) (ha2 : α < 2)
    (u : ℝ) (q : SpaceTime d) :
    Integrable (fun z => scaledCompensatedWave u (g q*z)) (levyMeasure α) ∧
    (∫ z, ‖scaledCompensatedWave u (g q*z)‖ ∂levyMeasure α) =
      g q ^ α * ∫ z, ‖scaledCompensatedWave u z‖ ∂levyMeasure α ∧
    (∫ z, scaledCompensatedWave u (g q*z) ∂levyMeasure α) =
      ((g q ^ α:ℝ):ℂ)*((stableNormalization α:ℝ):ℂ)*standardStableExponent α u := by
  refine ⟨?_,?_⟩
  · simpa only [scaledCompensatedWave,compensatedWave,mul_assoc] using integrable_stable_jump_char ha ha2 (u*g q)
  by_cases hz : g q = 0
  · simp [hz,Real.zero_rpow (zero_lt_one.trans ha).ne']
  have hpos := lt_of_le_of_ne (hg q) (Ne.symm hz)
  have hA := integral_levy_dilate (zero_lt_one.trans ha).le hpos (f := fun z => ‖scaledCompensatedWave u z‖)
    (continuous_scaledCompensatedWave u).norm.stronglyMeasurable
  have hB := integral_levy_dilate (zero_lt_one.trans ha).le hpos (f := scaledCompensatedWave u)
    (continuous_scaledCompensatedWave u).stronglyMeasurable
  have hsym : (∫ z, scaledCompensatedWave u z ∂levyMeasure α) = (stableNormalization α : ℂ)*standardStableExponent α u :=
    (integral_stable_jump_char ha ha2 u).trans (normalized_standardStableExponent ha ha2 u).symm
  exact ⟨hA,hB.trans (by rw [hsym,Complex.real_smul,mul_assoc])⟩

theorem deterministic_stable_symbol {g : SpaceTime d → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q)
    (hgp : Integrable (fun q => g q ^ α)) (ha : 1 < α) (ha2 : α < 2) (u : ℝ) :
    Integrable (fun w : Atom (Fin d → ℝ) => scaledCompensatedWave u (g (w.1,w.2.1)*w.2.2)) (intensity d α) ∧
    (∫ w : Atom (Fin d → ℝ), scaledCompensatedWave u (g (w.1,w.2.1)*w.2.2) ∂intensity d α) =
      ((∫ q, g q ^ α:ℝ):ℂ)*(stableNormalization α:ℂ)*standardStableExponent α u := by
  let F := fun w : Atom (Fin d → ℝ) => scaledCompensatedWave u (g (w.1,w.2.1)*w.2.2)
  let T : SpaceTime d × ℝ ≃ᵐ Atom (Fin d → ℝ) := MeasurableEquiv.prodAssoc
  have hT : MeasurePreserving T ((volume : Measure (SpaceTime d)).prod (levyMeasure α)) (intensity d α) :=
    measurePreserving_prodAssoc volume volume _
  have hm : Measurable F := (continuous_scaledCompensatedWave u).measurable.comp ((hg.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).mul (measurable_snd.comp measurable_snd))
  have Hi : Integrable (F ∘ T) (volume.prod (levyMeasure α)) := by
    apply (integrable_prod_iff (hm.comp T.measurable).aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun q => (wave_slices hg0 ha ha2 u q).1
    · change Integrable (fun q => ∫ z, ‖scaledCompensatedWave u (g q*z)‖ ∂levyMeasure α)
      simp_rw [fun q => (wave_slices hg0 ha ha2 u q).2.1]
      exact hgp.mul_const _
  refine ⟨(hT.integrable_comp_emb T.measurableEmbedding).mp Hi,?_⟩
  change (∫ w, F w ∂intensity d α) = _
  rw [← hT.integral_comp T.measurableEmbedding F]
  simp only [Function.comp_def] at Hi
  rw [integral_prod _ Hi]
  change (∫ q, ∫ z, scaledCompensatedWave u (g q*z) ∂levyMeasure α) = _
  simp_rw [fun q => (wave_slices hg0 ha ha2 u q).2.2]
  rw [integral_mul_const,integral_mul_const,integral_complex_ofReal]

/-- Sending the lower cutoff to zero retains the full compensated symbol. -/
theorem tendsto_deterministic_cutoff_symbol {g : SpaceTime d → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q)
    (hgp : Integrable (fun q => g q ^ α)) (ha : 1 < α) (ha2 : α < 2) (u : ℝ) :
    Tendsto (fun a => ∫ w, scaledCompensatedWave u (markAmplitude g (Ioi a) w) ∂intensity d α)
      (𝓝[>] (0:ℝ)) (𝓝 (((∫ q, g q ^ α:ℝ):ℂ)*(stableNormalization α:ℂ)*standardStableExponent α u)) := by
  let W := fun w : Atom (Fin d → ℝ) => scaledCompensatedWave u (g (w.1,w.2.1)*w.2.2)
  obtain ⟨hi,he⟩ := deterministic_stable_symbol hg hg0 hgp ha ha2 u
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖W w‖)
  · exact .of_forall fun a => ((continuous_scaledCompensatedWave u).measurable.comp
      (measurable_markAmplitude hg measurableSet_Ioi)).aestronglyMeasurable
  · exact .of_forall fun a => ae_of_all _ fun w => by
      unfold markAmplitude
      by_cases h : w.2.2 ∈ Ioi a
      · rw [indicator_of_mem h,id_eq]
      · simp [indicator_of_notMem h]
  · exact hi.norm
  · have hpos : ∀ᵐ w ∂intensity d α, 0 < w.2.2 := by
      have h₁ : ∀ᵐ w : (Fin d → ℝ) × ℝ ∂volume.prod (levyMeasure α), 0 < w.2 :=
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin d → ℝ))) (ν := levyMeasure α)).tendsto_ae (ae_pos_levyMeasure α)
      exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin d → ℝ)).prod (levyMeasure α))).tendsto_ae h₁
    filter_upwards [hpos] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hw)] with a ha'
    rw [markAmplitude,indicator_of_mem (show w.2.2 ∈ Ioi a from ha'),id_eq]

end StablePAM
