/-
**The mild equation (1.7)** for the solution `u` of Theorem 2.4, with the predictable version
`uStar` of `u` in the integrand:

    u(t,x) = 1 + lim_{a↓0} ∫ ρ_{t−s}(x−y) β z 1_{z>a} u(s−,y) (N − μ)(ds,dy,dz),

with convergence in probability. This module assembles the equation from the
small-mark limit and also gives a criterion using the functionals Ψ.
The unconditional theorem is `tendstoInMeasure_mild_unconditional` in
`StablePAM.Solution.MildLocalized`.

Proof.  Almost surely `J(Gmild) = (u_{(a,∞)}(t,x) − 1) + J(H_{>1}) + J(H_{≤1})`
(`ae_compInt_Gmild_eq`).  The first term tends to `u(t,x) − 1` in `L¹` (Theorem 2.4), the
second to `0` in `L¹` (`tendsto_compInt_Hbig`), the third to `0` in probability
(`tendstoInMeasure_compInt_Hsmall`).
-/
import StablePAM.Solution.MildSmall

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- Assemble the mild equation from convergence in probability of the small-mark error. -/
theorem tendstoInMeasure_mild_of_small (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1)
    (h3 : TendstoInMeasure P (fun a ω => compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω))
      (𝓝[>] 0) (fun _ => 0)) :
    TendstoInMeasure P (fun a ω => compInt (Gmild α β a q) (intensity d α) (N ω)) (𝓝[>] 0)
      (fun ω => solLimit N α β P q ω - 1) := by
  have h1 : TendstoInMeasure P (fun a ω => (cutoffSolTop α β a (N ω) q).toReal - 1) (𝓝[>] 0)
      (fun ω => solLimit N α β P q ω - 1) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      ((tendsto_cutoffSolTop (N := N) (P := P) (β := β) hM hα hα2 hαd hβ q hq).1.congr'
        (Eventually.of_forall fun a => ?_))
    congr 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  have h2 : TendstoInMeasure P
      (fun a ω => compInt (Hpart α β a q (Ioi 1)) (intensity d α) (N ω)) (𝓝[>] 0)
      (fun _ => 0) := by
    refine tendstoInMeasure_of_lintegral (fun a => ?_)
      ((tendsto_compInt_Hbig hM hα hα2 hαd hβ q).congr' (Eventually.of_forall fun a => ?_))
    · exact ((measurable_compInt_kernel N (measurable_Hpart α β a q measurableSet_Ioi)).sub
        measurable_const).aestronglyMeasurable
    · simp only [sub_zero]
  refine tendstoInMeasure_congr (tendstoInMeasure_add (tendstoInMeasure_add h1 h2) h3) ?_
    (Eventually.of_forall fun ω => by simp only [add_zero])
  filter_upwards [self_mem_nhdsWithin] with a ha
  filter_upwards [ae_compInt_Gmild_eq hM hα hα2 hαd hβ ha hq] with ω hω
  rw [hω]

/-- **Mild equation (1.7).**  Under the finiteness of `Ψ_p(N_>)` and `Ψ_{p'}(N_>)`:
`J(Gmild α β a (t,x)) → u(t,x) − 1` in probability as `a ↓ 0`. -/
theorem tendstoInMeasure_mild (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {p p' : ℝ} (hαp : α < p)
    (hpp : p < p') (hp2 : p' < 2) {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1)
    (hΦ : ∀ᵐ ω ∂P, Psi α β p q ((N ω).restrict (markSet (Ioi 1))) < ∞
      ∧ Psi α β p' q ((N ω).restrict (markSet (Ioi 1))) < ∞) :
    TendstoInMeasure P (fun a ω => compInt (Gmild α β a q) (intensity d α) (N ω)) (𝓝[>] 0)
      (fun ω => solLimit N α β P q ω - 1) :=
  tendstoInMeasure_mild_of_small hM hα hα2 hαd hβ hq
    (tendstoInMeasure_compInt_Hsmall hM hα hα2 hαd hβ hαp hpp hp2 q hΦ)

/-- **Predictable version.**  `uStar α β (N ω) (t,x) = u(t,x)(ω)` almost surely, for every
`(t,x)` with `t ≥ 0`, and `uStar` does not change when an atom at a time `≥ t` is added. -/
theorem predictable_version (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) :
    Measurable (fun u : (ℝ × (Fin d → ℝ)) × Measure (Atom (Fin d → ℝ)) => uStar α β u.2 u.1)
      ∧ (∀ (m : Measure (Atom (Fin d → ℝ))) (x : Atom (Fin d → ℝ)) (q : ℝ × (Fin d → ℝ)),
          q.1 ≤ x.1 → uStar α β (m + Measure.dirac x) q = uStar α β m q)
      ∧ ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → ∀ᵐ ω ∂P, uStar α β (N ω) q = solLimit N α β P q ω :=
  ⟨measurable_uStar α β, fun m _ _ h => uStar_add_dirac α β m h,
    fun _ hq => ae_uStar_eq hM hα hβ hq⟩

end StablePAM
