import StablePAM.Corollaries.SpatialMeanRate
import StablePAM.Corollaries.SpatialStrongLaw

/-! Spatial law of large numbers for the full stable PAM, along all positive real radii. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace StablePAM

theorem spatialMean_law_of_large_numbers {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β t : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hdim : 1≤d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hb : 0≤β) (hb1 : β≤1) :
    (∀ᵐ ω ∂P, Tendsto (fun R => spatialMean α β R t (N ω)) atTop (𝓝 1)) ∧
    Tendsto (fun R => ∫ ω, |spatialMean α β R t (N ω)-1| ∂P) atTop (𝓝 0) := by
  obtain ⟨q,hq,hqa⟩ := exists_between ha
  obtain ⟨C,hC,H⟩ := spatialMean_L1_rate ha ha2 hd ht hq hqa
  have hdim' : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hq' : 0<1-1/q := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hq)).mpr hq)
  apply spatialMean_convergence_of_rate hN ha ha2 hd hb ht.le (mul_pos hdim' hq') hC
  exact (eventually_ge_atTop (Real.exp 1)).mono (fun R hr => H hN hb hb1 R hr)

end StablePAM
