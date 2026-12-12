import StablePAM.Main.SpatialCriticalEquivalence
import StablePAM.Windows.ManuscriptNormalization
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Theorem 1.1 for the manuscript's centered integral and a realization of the
target white noise on the very same configuration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM.SectionFour
open WindowFubini
theorem spatial_average_stable_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α t B : ℝ} {β : ℝ → ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d)
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hβ : ∀ᶠ R in atTop,0<β R ∧ β R≤B) :
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P α (rawCubeAmplitude d 1 t) Z ∧
      (TendstoInDistribution (fun R ω => R^(-(d:ℝ)/α)/β R *
          ∫ x,uStar α (β R) (N ω) (t,x)-1 ∂boxMeasure d R) atTop Z (fun _ => P) P ↔
        Tendsto (fun R => (β R)^α*Real.log R) atTop (𝓝 0)) := by
  obtain ⟨_,Z,_,hZ,_,hlaw⟩ := exists_window_stable_integrals (isStandardStableLaw_standardStableLaw ha ha2) hN ha ha2 (R := 1) zero_lt_one ht
  have amp : sharpStableAmplitude d α 1 t = rawCubeAmplitude d 1 t := by
    rw [sharpStableAmplitude_eq_const_mul_rawCube]; simp
  refine ⟨Z,amp ▸ hZ,?_⟩
  let X := fun (R:ℝ) ω => R^(-(d:ℝ)/α)/β R * ∫ x,uStar α (β R) (N ω) (t,x)-1 ∂boxMeasure d R
  have mX (R : ℝ) : Measurable (X R) := by
    have h := (measurable_uStar α (β R) (d := d)).comp
      (show Measurable (fun v : Ω × (Fin d → ℝ) => ((t,v.2),N v.1)) from
       ((measurable_const.prodMk measurable_snd).prodMk (N.measurable.comp measurable_fst)))
    exact measurable_const.mul ((h.sub measurable_const).stronglyMeasurable.integral_prod_right'.measurable)
  let μ : ℝ → ProbabilityMeasure ℝ := fun R => (⟨P.map (X R),(Measure.isProbabilityMeasure_map_iff (mX R).aemeasurable).2 inferInstance⟩ : ProbabilityMeasure ℝ)
  let ν : ProbabilityMeasure ℝ := (⟨P.map Z,(Measure.isProbabilityMeasure_map_iff hZ.measurable.aemeasurable).2 inferInstance⟩ : ProbabilityMeasure ℝ)
  have hlim : ν = sharpBoxProbabilityLaw d α t (standardStableLaw α ha ha2) := Subtype.ext hlaw
  have heq : μ =ᶠ[atTop] fun R => fullWindowProbabilityLaw N P α (β R) R t := by
    filter_upwards [hβ] with R hR
    exact Subtype.ext (Measure.map_congr (fullWindowAverage_eq_centered_integral_ae (R := R) hN ha ha2 hd hR.1.le ht.le).symm)
  have hiff := fullWindowLaw_weak_iff hN hdim ha ha2 hd ht hβ
  constructor
  · intro h
    apply hiff.mp
    rw [← hlim]
    exact ((show Tendsto μ atTop (𝓝 ν) from h.tendsto).congr' heq)
  · intro h
    refine ⟨fun R => (mX R).aemeasurable,hZ.measurable.aemeasurable,?_⟩
    change Tendsto μ atTop (𝓝 ν)
    rw [hlim]
    exact (hiff.mpr h).congr' heq.symm

end StablePAM.SectionFour
