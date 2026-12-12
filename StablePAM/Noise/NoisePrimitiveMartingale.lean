import StablePAM.Corollaries.RectangleConvergence
import StablePAM.Noise.DisjointNoise
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping

/-! Cumulative integrable deterministic marks on the natural continuous-time Poisson filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α : ℝ}

def timePast (d : ℕ) (s : ℝ) : Set (WindowAtom d) := Prod.fst ⁻¹' Iic s
theorem timePast_measurable (d : ℕ) (s : ℝ) : MeasurableSet (timePast d s) := measurable_fst measurableSet_Iic

noncomputable def timeNoiseFiltration (N : Kernel Ω (WindowAtom d)) : Filtration ℝ (mΩ) where
  seq s := MeasurableSpace.comap (fun ω => (N ω).restrict (timePast d s)) inferInstance
  mono' := by
    intro s t h
    have A : timePast d s ⊆ timePast d t := preimage_mono (Iic_subset_Iic.mpr h)
    have he : (fun ω => (N ω).restrict (timePast d s)) =
        (fun n : Measure (WindowAtom d) => n.restrict (timePast d s)) ∘ (fun ω => (N ω).restrict (timePast d t)) := by
      funext ω; simp [Measure.restrict_restrict (timePast_measurable d s),inter_eq_left.mpr A]
    dsimp only
    rw [he,←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrict_measure (timePast_measurable d s)).comap_le
  le' s := ((measurable_restrict_measure (timePast_measurable d s)).comp N.measurable).comap_le

noncomputable def markedMass (μ : Measure (WindowAtom d)) (f : WindowAtom d → ℝ)
    (S : Set (WindowAtom d)) (n : Measure (WindowAtom d)) : ℝ :=
  (∫ z in S,f z ∂n) - ∫ z in S,f z ∂μ

lemma measurable_markedMass {f : WindowAtom d → ℝ} (hf : Measurable f) (hp : ∀ z, 0 ≤ f z)
    (μ : Measure (WindowAtom d)) {S : Set (WindowAtom d)} (hS : MeasurableSet S) :
    Measurable (markedMass μ f S) :=
  ((measurable_integral_nonnegative hf hp).comp (measurable_restrict_measure hS)).sub measurable_const

private theorem markedMass_compInt (μ : Measure (WindowAtom d)) (f : WindowAtom d → ℝ) {S : Set (WindowAtom d)}
    (hS : MeasurableSet S) (n : Measure (WindowAtom d)) :
    markedMass μ f S n = compInt (fun z _ => S.indicator f z) μ n := by
  simp only [markedMass,compInt,integral_indicator hS]

lemma markedMass_integrable {f : WindowAtom d → ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (hf : Measurable f) (hp : ∀ x,0 ≤ f x) (hi : Integrable f (intensity d α)) {S : Set (WindowAtom d)} (hS : MeasurableSet S) :
    Integrable (fun ω => markedMass (intensity d α) f S (N ω)) P := by
  refine ⟨((measurable_markedMass hf hp _ hS).comp N.measurable).aestronglyMeasurable,?_⟩
  simp_rw [markedMass_compInt _ _ hS]
  have H := lintegral_compInt_le (G := fun z _ => S.indicator f z) (meckeOn_of_satisfiesMecke hN univ)
    ((hf.indicator hS).comp measurable_fst) (fun _ _ h => (h trivial).elim) (fun _ _ _ _ => rfl)
  simp only [lintegral_const,measure_univ,mul_one] at H
  exact H.trans_lt (ENNReal.mul_lt_top (by norm_num) (hi.indicator hS).2)

lemma markedMass_centered {f : WindowAtom d → ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (hf : Measurable f) (hi : Integrable f (intensity d α)) {S : Set (WindowAtom d)} (hS : MeasurableSet S) :
    (∫ ω, markedMass (intensity d α) f S (N ω) ∂P) = 0 := by
  simp_rw [markedMass_compInt _ _ hS]
  exact integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ) ((hf.indicator hS).comp measurable_fst)
    (fun _ _ h => (h trivial).elim) (fun _ _ _ _ => rfl) (by simpa using (hi.indicator hS).2.ne)

lemma ae_markedMass_cadlag {f : WindowAtom d → ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (hf : Measurable f) (hi : Integrable f (intensity d α)) :
    ∀ᵐ ω ∂P, IsCadlag fun s => markedMass (intensity d α) f (timePast d s) (N ω) := by
  have H (ν : Measure (WindowAtom d)) (h : Integrable f ν) : IsCadlag (timePrimitive Prod.fst ν f) :=
    ⟨isRightContinuous_iff_continuousWithinAt_Ici.mpr (timePrimitive_right measurable_fst h),
      fun s => ⟨_,timePrimitive_left measurable_fst h s⟩⟩
  filter_upwards [ae_integrable_deterministic hN hf hi] with ω hω
  exact (H _ hω).sub (H _ hi)

attribute [local irreducible] markedMass

theorem markedMass_martingale {f : WindowAtom d → ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (hf : Measurable f) (hp : ∀ x,0 ≤ f x) (hi : Integrable f (intensity d α)) :
    Martingale (fun s ω => markedMass (intensity d α) f (timePast d s) (N ω)) (timeNoiseFiltration N) P := by
  let μ := intensity d α
  let M := fun s ω => markedMass μ f (timePast d s) (N ω)
  let ℱ := timeNoiseFiltration N
  have had : StronglyAdapted ℱ M := by
    intro s
    unfold M markedMass
    exact (((measurable_integral_nonnegative hf hp).comp (comap_measurable (fun ω => (N ω).restrict (timePast d s)))).sub measurable_const).stronglyMeasurable
  refine ⟨had,?_⟩
  intro s t hst
  let S := timePast d t \ timePast d s
  have hs := timePast_measurable d s
  have ht := timePast_measurable d t
  have hS : MeasurableSet S := ht.diff hs
  have hsub : timePast d s ⊆ timePast d t := preimage_mono (Iic_subset_Iic.mpr hst)
  let D := fun ω => markedMass μ f S (N ω)
  have hd : Integrable D P := markedMass_integrable hN hf hp hi hS
  have he : M t =ᵐ[P] M s + D := by
    filter_upwards [ae_integrable_deterministic hN hf hi] with ω hiω
    have iden (ν : Measure (WindowAtom d)) (h : Integrable f ν) :
        (∫ z in timePast d t,f z ∂ν) = (∫ z in timePast d s,f z ∂ν) + ∫ z in S,f z ∂ν := by
      rw [←setIntegral_union disjoint_sdiff_right hS h.integrableOn h.integrableOn,union_sdiff_cancel hsub]
    simp only [M,D,markedMass,Pi.add_apply]
    rw [iden _ hiω,iden _ hi]; ring
  have hm : MeasurableSpace.comap (fun ω => (N ω).restrict S) inferInstance ≤ mΩ := ((measurable_restrict_measure hS).comp N.measurable).comap_le
  have hDP : StronglyMeasurable[MeasurableSpace.comap (fun ω => (N ω).restrict S) inferInstance] D := by
    unfold D markedMass
    exact (((measurable_integral_nonnegative hf hp).comp (comap_measurable (fun ω => (N ω).restrict S))).sub measurable_const).stronglyMeasurable
  have hind : Indep (MeasurableSpace.comap (fun ω => (N ω).restrict S) inferInstance) (ℱ s) P := indepFun_restrict_noise hN hS hs (by
    rw [show S ∩ timePast d s = ∅ from (disjoint_sdiff_left).inter_eq,measure_empty])
  have h0 := condExp_indep_eq hm (ℱ.le s) hDP hind
  have hh : (∫ ω, D ω ∂P) = 0 := markedMass_centered hN hf hi hS
  rw [hh] at h0
  exact (condExp_congr_ae he).trans ((condExp_add (markedMass_integrable hN hf hp hi hs) hd _).trans (by
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (had s) (markedMass_integrable hN hf hp hi hs)]
    filter_upwards [h0] with ω hω
    change M s ω + P[D | ℱ s] ω = M s ω
    rw [hω,add_zero]))

end StablePAM.SectionFour
