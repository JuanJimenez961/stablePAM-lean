import StablePAM.Main.SpatialCriticalEquivalence
import StablePAM.Blocks.PairCoefficientControls
/-! The unbounded-budget obstruction at fixed unit coupling. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace StablePAM.SectionFour
/-- At unit coupling, for every admissible dimension, index and positive time, the
normalized spatial average does not converge in law to the sharp stable noise. -/
theorem unit_coupling_not_tendsto_sharp_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) :
    ¬ Tendsto (fun R => fullWindowProbabilityLaw N P α 1 R t) atTop
      (𝓝 (sharpBoxProbabilityLaw d α t (standardStableLaw α ha ha2))) := by
  intro h
  have H := (fullWindowLaw_weak_iff (β := fun _ => 1) (B := 1) hN hdim ha ha2 hd ht
    (Eventually.of_forall fun _ => ⟨zero_lt_one,le_rfl⟩)).mp h
  have hhi := (unit_coupling_unbounded_rate α).eventually_ge_atTop 1
  have hlo := H.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨R,h₁,h₂⟩ := (hhi.and hlo).exists
  exact h₂.not_ge h₁

end StablePAM.SectionFour
