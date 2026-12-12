import StablePAM.Main.AdditiveSpatialLimit

/-! A separate build target for the introductory additive heat equation.
The statement spells out the pointwise convolution and the unit-cube noise. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Additive

/-- At each fixed positive observation time, the normalized spatial average
of the additive mild solution converges in law along all real radii. -/
theorem spatial_average {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (StablePAM.Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t : ℝ}
    (hN : SatisfiesMecke N P (StablePAM.intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ))) (hβ : 0 < β) (ht : 0 < t) :
    ∃ (v : (Fin d → ℝ) → Ω → ℝ) (Z : Ω → ℝ),
      Measurable (Function.uncurry v) ∧
      (∀ x, StablePAM.IsDetStableIntegral N P α
        (fun q => β * (if q.1 ∈ Ioo 0 t then (StablePAM.heat (t - q.1) x q.2).toReal else 0))
        (v x)) ∧
      StablePAM.IsDetStableIntegral N P α
        (((Ioo 0 t) ×ˢ (Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1))).indicator (fun _ => 1)) Z ∧
      TendstoInDistribution
        (fun (R : ℝ) ω => (β * R ^ ((d : ℝ) / α))⁻¹ *
          ∫ x in Icc (fun _ => -R) (fun _ => R), v x ω)
        atTop Z (fun _ => P) P := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨hα2, hαd⟩ := lt_min_iff.mp hsub
  have hlt : α - 1 < 2 / (d : ℝ) := by linarith
  have hprod := (lt_div_iff₀ hd').mp hlt
  have hγ : (d : ℝ) * (α - 1) / 2 < 1 := by linarith [mul_comm (d : ℝ) (α - 1)]
  exact StablePAM.SectionFour.Additive.exists_spatial_limit hN hd hα hα2 hγ hβ ht

end Additive
