import StablePAM.Noise.PoissonCharacteristic
import StablePAM.Noise.LevySymbol
import StablePAM.Solution.CompensatedExt

/-! Separation of the spatial amplitude and marks in deterministic compensated integrals. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ}
abbrev SpaceTime (d : ℕ) := ℝ × (Fin d → ℝ)

noncomputable def markAmplitude (g : SpaceTime d → ℝ) (I : Set ℝ) (p : Atom (Fin d → ℝ)) : ℝ :=
  g (p.1,p.2.1) * I.indicator id p.2.2

theorem measurable_markAmplitude {g : SpaceTime d → ℝ} (hg : Measurable g) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (markAmplitude g I) := (hg.comp (by fun_prop : Measurable fun p : Atom (Fin d → ℝ) =>
      (p.1,p.2.1))).mul ((measurable_id.indicator hI).comp (by fun_prop))

theorem markAmplitude_nonneg {g : SpaceTime d → ℝ} (hg : ∀ q, 0 ≤ g q) {I : Set ℝ} (hI : I ⊆ Ioi 0)
    (p : Atom (Fin d → ℝ)) : 0 ≤ markAmplitude g I p :=
  mul_nonneg (hg _) (indicator_nonneg (fun z hz => (hI hz).le) _)

theorem integrable_markAmplitude {g : SpaceTime d → ℝ} (hg : Integrable g) {I : Set ℝ} {α : ℝ}
    (hi : Integrable (I.indicator id) (levyMeasure α)) : Integrable (markAmplitude g I) (intensity d α) :=
  (measurePreserving_prodAssoc volume volume (levyMeasure α)).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding |>.mp (hg.mul_prod hi)

theorem lintegral_markAmplitude_power {g : SpaceTime d → ℝ} (hg : Measurable g) {I : Set ℝ}
    (hI : MeasurableSet I) (hIp : I ⊆ Ioi 0) (hg0 : ∀ q, 0 ≤ g q) {p : ℝ} (hp : 0 < p) (α : ℝ) :
    (∫⁻ w, ‖markAmplitude g I w‖ₑ^p ∂intensity d α) =
    (∫⁻ q, ENNReal.ofReal (g q ^ p)) * ∫⁻ z in I, ENNReal.ofReal (z^p) ∂levyMeasure α := by
  let F := fun w : Atom (Fin d → ℝ) => ‖markAmplitude g I w‖ₑ^p
  change (∫⁻ w, F w ∂(volume.prod (volume.prod (levyMeasure α)))) = _
  rw [← (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Fin d → ℝ))
    (levyMeasure α)).lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding F]
  have e (w : SpaceTime d × ℝ) : F (MeasurableEquiv.prodAssoc w) =
      ENNReal.ofReal (g w.1 ^ p) * I.indicator (fun z => ENNReal.ofReal (z^p)) w.2 := by
    change ‖g w.1*I.indicator id w.2‖ₑ^p = _
    by_cases hz : w.2 ∈ I
    · rw [indicator_of_mem hz,indicator_of_mem hz,id_eq,eNorm_mul,Real.eNorm_eq_ofReal (hg0 _),
        Real.eNorm_eq_ofReal (hIp hz).le,ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_nonneg (hg0 _) hp.le,ENNReal.ofReal_rpow_of_nonneg (hIp hz).le hp.le]
    · simp [indicator_of_notMem hz,ENNReal.zero_rpow_of_pos hp]
  simp_rw [e]
  have hm : Measurable (I.indicator fun z : ℝ => ENNReal.ofReal (z^p)) := (measurable_id.pow_const p).ennreal_ofReal.indicator hI
  rw [lintegral_prod_mul (hg.pow_const p).ennreal_ofReal.aemeasurable hm.aemeasurable,lintegral_indicator hI]
  rfl

theorem integrable_mark_above {α a : ℝ} (ha : 1 < α) (hcut : 0 < a) :
    Integrable ((Ioi a).indicator id) (levyMeasure α) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  refine ⟨measurable_id.aestronglyMeasurable,?_⟩
  change (∫⁻ z in Ioi a, ‖z‖ₑ ∂levyMeasure α) < ∞
  calc
    _ = ∫⁻ z in Ioi a, ENNReal.ofReal z ∂levyMeasure α := setLIntegral_congr_fun measurableSet_Ioi
      fun z hz => Real.eNorm_eq_ofReal (hcut.trans hz).le
    _ < _ := (lintegral_levy_large_one ha hcut).trans_lt ENNReal.ofReal_lt_top

theorem integrable_mark_band {α a b : ℝ} (ha : 1 < α) (hcut : 0 < a) :
    Integrable ((Ioc a b).indicator id) (levyMeasure α) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (((integrable_indicator_iff measurableSet_Ioi).mp (integrable_mark_above ha hcut)).mono_set Ioc_subset_Ioi_self)

theorem ae_integrable_deterministic {Ω : Type*} [MeasurableSpace Ω] {N : Kernel Ω (Atom (Fin d → ℝ))}
    [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (Atom (Fin d → ℝ))}
    [SigmaFinite μ] (hN : SatisfiesMecke N P μ) {f : Atom (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable f μ) : ∀ᵐ ω ∂P, Integrable f (N ω) := by
  have h := hN.mecke (fun x _ => ‖f x‖ₑ) (hf.eNorm.comp measurable_fst) (hf.eNorm.comp measurable_fst)
  simp only [lintegral_const,measure_univ,one_mul,mul_one] at h
  exact (ae_lt_top (hf.eNorm.lintegral_kernel (κ := N)) (h.trans_ne hi.2.ne)).mono
    (fun ω hω => ⟨hf.aestronglyMeasurable,hω⟩)

end StablePAM
