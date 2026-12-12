import StablePAM.Noise.SharpNoiseUniformLimit

/-! A càdlàg modification of the sharp stable integral process in Corollary 1.3. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α : ℝ}

/-- All paths of this version are càdlàg on the real line. For every nonnegative deterministic
time its value is the lower-cutoff L¹ limit of the compensated integral on (0,t) × B. -/
theorem exists_cadlag_rectangleSharp_process (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    (hl : l ≤ u) (ha : 1<α) (ha2 : α<2) :
    ∃ Z : ℝ → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t => Z t ω) ∧
      ∀ t,0 ≤ t → IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) (Z t) := by
  classical
  obtain ⟨k,hk,hunif⟩ := exists_uniform_sharpCutPath_subsequence hN l u hl ha ha2
  let X := fun n t ω => sharpCutPath l u α (invLevel (k n)) t (N ω)
  let Y := fun t ω => liminf (fun n => X n t ω) atTop
  have hX (n) (t : ℝ) : Measurable (X n t) := (measurable_sharpCutPath l u (invLevel_pos _).le).comp N.measurable
  have hY (t : ℝ) : Measurable (Y t) := Measurable.liminf fun n => hX n t
  have hpath : ∀ᵐ ω ∂P, (∀ t : ℝ,Tendsto (fun n => X n t ω) atTop (𝓝 (Y t ω))) ∧ IsCadlag (fun t => Y t ω) := by
    filter_upwards [hunif,ae_all_iff.mpr (fun n => ae_sharpCutPath_cadlag hN l u hl ha (invLevel_pos (k n)))] with ω hu hc
    exact cadlag_geometric_limit (fun n t => X n t ω) hc hu
  obtain ⟨B,hBsub,hBm,hBnull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hpath.mono fun _ h => h.2))
  let Z := fun t => Bᶜ.indicator (Y t)
  have hZY (t) : Z t =ᵐ[P] Y t := by
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ B from ae_iff.mpr (by simpa using hBnull)] with ω hω
    exact indicator_of_mem hω _
  refine ⟨Z,fun t => (hY t).indicator hBm.compl,?_,?_⟩
  · intro ω
    by_cases h : ω ∈ B
    · have he (t) : Z t ω = 0 := indicator_of_notMem (show ω ∉ Bᶜ from not_not.mpr h) _
      simp only [he]; exact IsCadlag.const
    · have hc : IsCadlag (fun t => Y t ω) := by_contra fun hn => h (hBsub hn)
      have he (t) : Z t ω = Y t ω := indicator_of_mem h _
      simpa only [he] using hc
  · intro t ht
    obtain ⟨V,hV,_⟩ := exists_rectangleSharpIntegral hN ha ha2 l u hl zero_lt_one ht
    have hcut : Tendsto (fun n => invLevel (k n)) atTop (𝓝[>] 0) :=
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩).comp hk
    have haelim := tendstoInMeasure_of_tendsto_ae (μ := P) (f := fun n => X n t)
      (fun n => (hX n t).aestronglyMeasurable) (hpath.mono fun ω hω => hω.1 t)
    have hprob := hV.inMeasure.comp hcut
    have hprob' : TendstoInMeasure P (fun n => X n t) atTop V :=
      hprob.congr_left fun n => (ae_sharpCutPath_eq (a := invLevel (k n)) hN l u t).mono fun _ h => h.symm
    have he : Z t =ᵐ[P] V := (hZY t).trans (tendstoInMeasure_ae_unique haelim hprob')
    refine ⟨(hY t).indicator hBm.compl,hV.integrable.congr he.symm,?_⟩
    exact hV.cutoff_l1.congr' (.of_forall fun a => eLpNorm_congr_ae
      ((EventuallyEq.rfl (f := fun ω => detMarkIntegral α (rectangleSharpAmplitude l u α 1 t) (Ioi a) (N ω))).sub he.symm))

end StablePAM.SectionFour
