import StablePAM.Comparison.ComparisonItoEnvelope

/-! Increasing the upper time of an absolutely integrable expected marked integral. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
namespace StablePAM.SectionFour

theorem nested_time_slab_tendsto {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [SFinite P] {ν : Measure A} [SFinite ν] {τ : A → ℝ} (hτ : Measurable τ)
    {F : Ω → A → ℝ} {t : ℝ}
    (hf : Integrable (uncurry F) (P.prod (ν.restrict (τ ⁻¹' Ioo 0 t)))) :
    Tendsto (fun s => ∫ ω, ∫ p in τ ⁻¹' Ioc 0 s, F ω p ∂ν ∂P) (𝓝[<] t)
      (𝓝 (∫ ω, ∫ p in τ ⁻¹' Ioo 0 t, F ω p ∂ν ∂P)) := by
  let S := τ ⁻¹' Ioo 0 t
  let σ := ν.restrict S
  let κ := P.prod σ
  let stamp := fun v : Ω × A => τ v.2
  have hm : Measurable stamp := hτ.comp measurable_snd
  have id (s : ℝ) (hs : s < t) :
      timePrimitive stamp κ (uncurry F) s = ∫ ω, ∫ p in τ ⁻¹' Ioc 0 s, F ω p ∂ν ∂P := by
    rw [timePrimitive,← integral_indicator (hm measurableSet_Iic),integral_prod _ (hf.indicator (hm measurableSet_Iic))]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    change (∫ p, (τ ⁻¹' Iic s).indicator (F ω) p ∂σ) = _
    rw [integral_indicator (hτ measurableSet_Iic),Measure.restrict_restrict (hτ measurableSet_Iic)]
    congr 2
    ext p
    change (τ p ≤ s ∧ 0 < τ p ∧ τ p < t) ↔ 0 < τ p ∧ τ p ≤ s
    grind
  have fin : timePrelimit stamp κ (uncurry F) t = ∫ ω, ∫ p in S, F ω p ∂ν ∂P := by
    have hs : ∀ᵐ p ∂σ, p ∈ S := ae_restrict_mem (hτ measurableSet_Ioo)
    have hσ : ∀ᵐ v ∂κ, stamp v < t :=
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := σ)).tendsto_ae (hs.mono fun _ h => h.2)
    have he : stamp ⁻¹' Iio t =ᵐ[κ] univ := ae_eq_univ.mpr hσ
    rw [timePrelimit,Measure.restrict_congr_set he,Measure.restrict_univ]
    exact integral_prod _ hf
  rw [← fin]
  apply (timePrimitive_left hm hf t).congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
  exact id s hs

end StablePAM.SectionFour
