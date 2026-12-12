import StablePAM.Blocks.SpatialProjection
import StablePAM.Blocks.SpatialCenteredMoment

/-! Thin spatial sets for the full PAM, with the constants of the manuscript. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM

private lemma thin_root {d : ℕ} {L q M G v : ℝ} (hL : 0 < L) (hq : 1 < q)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hv : 0 ≤ v) :
    (((3:ℝ)^d)^(q-1)*(2*((L^d)^(q-1)*(G^q*M)*v)))^(1/q) =
      2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*G*L^((d:ℝ)*(1-1/q))*v^(1/q) := by
  have hp : 0 < q := by linarith
  simp (disch := positivity) only [Real.mul_rpow,← Real.rpow_mul,← Real.rpow_natCast_mul]
  rw [show q*(1/q) = 1 by field_simp, Real.rpow_one, show (d:ℝ)*(q-1)*(1/q) = d*(1-1/q) by field_simp]
  ring

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β q t L G M : ℝ}

/-- Lemma on integrals over bounded sets, with any admissible uniform centered
moment `M`, so that the manuscript's choice `M_q^*` is allowed. -/
theorem full_thin_set_bound_of_moment (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hb : 0 ≤ β)
    (ht : 0 < t) (hL : 0 < L) (hq : 1 < q) (hq2 : q ≤ 2) (hM : 0 ≤ M)
    (hI : ∀ x, Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P)
    (hMom : ∀ x, (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ M)
    {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (hG : 0 ≤ G) (hgb : ∀ x, |g x| ≤ G) :
    (∫ ω, |∫ x in E, g x*(uStar α β (N ω) (t,x)-1)| ∂P) ≤
      4*(d:ℝ)*Real.exp (-(L^2)/(2*t))*(∫ x in E, |g x|) +
      2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*G*L^((d:ℝ)*(1-1/q))*(volume.real E)^(1/q) := by
  let F (x : Fin d → ℝ) (ω : Ω) := g x*(uStar α β (N ω) (t,x)-1)
  let C := 4*(d:ℝ)*Real.exp (-(L^2)/(2*t))
  let e (x : Fin d → ℝ) := C*|g x|
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  have hgI : IntegrableOn g E := (integrable_const G).mono' hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hf : Measurable (uncurry F) := (hg.comp measurable_fst).mul (((measurable_uStar α β).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))).sub measurable_const)
  have hp : 0 < q := by linarith
  have heq (x ω) : |F x ω|^q = |g x|^q * |uStar α β (N ω) (t,x)-1|^q := by dsimp only [F]; rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hi (x) : Integrable (fun ω => |F x ω|^q) P := by simp_rw [heq]; exact (hI x).const_mul _
  have hmo (x) : (∫ ω, |F x ω|^q ∂P) ≤ G^q*M := by
    simp_rw [heq,integral_const_mul]; exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hgb x) hp.le) (hMom x) (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg hG q)
  have hz (x) : ∫ ω, F x ω ∂P = 0 := by
    obtain ⟨_,h₁,_,h₂⟩ := tendsto_cutoffSolTop hN ha ha2 hd hb (t,x) ht.le
    have hU := ae_uStar_eq hN ha hb (q := (t,x)) ht.le
    have hu : Integrable (fun ω => uStar α β (N ω) (t,x)) P := h₁.congr (hU.mono fun _ h => h.symm)
    dsimp [F]; rw [integral_const_mul,integral_sub hu (integrable_const _),integral_congr_ae hU,h₂]; simp
  have herr (j : Fin d → ℤ) := full_spatial_projection_error (E := E ∩ spatialGridCell L j) (U := spatialGridEnlarged L j) hN ha ha2 hd hb ht hL.le (hE.inter (measurableSet_spatialGridCell L j)) (measurableSet_spatialGridEnlarged L j)
      (fun _ hx => spatialGridEnlarged_contains_ball hx.2) hg (hgI.mono_set inter_subset_left)
  have h := thin_set_from_localization (F := F) (e := e) hN hE hEb hL hq hq2 (mul_nonneg (Real.rpow_nonneg hG _) hM) hf hi hmo hz (hgI.abs.const_mul C) (fun j => by dsimp [e]; rw [integral_const_mul]; exact herr j)
  simpa only [e,C,integral_const_mul, thin_root hL hq hM hG measureReal_nonneg] using h

/-- The full thin-set estimate with an explicit moment constant independent of `β ∈ [0,1]`.
No moment or localization hypothesis is needed for this version. -/
theorem full_thin_set_bound (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (ht : 0 < t) (hL : 0 < L) (hq : 1 < q) (hqa : q < α)
    {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (hG : 0 ≤ G) (hgb : ∀ x, |g x| ≤ G) :
    (∫ ω, |∫ x in E, g x*(uStar α β (N ω) (t,x)-1)| ∂P) ≤
      4*(d:ℝ)*Real.exp (-(L^2)/(2*t))*(∫ x in E, |g x|) +
      2^(1/q)*3^((d:ℝ)*(1-1/q))*(1+momentConst d α q t)^(1/q)*G*L^((d:ℝ)*(1-1/q))*(volume.real E)^(1/q) := by
  have H := uStar_centered_q_moment hN ha ha2 hd hb hb1 ht.le hq hqa
  apply full_thin_set_bound_of_moment hN ha ha2 hd hb ht hL hq (hqa.trans ha2).le (by unfold momentConst; positivity) (fun x => (H x).1) (fun x => (H x).2) hE hEb hg hG hgb

end StablePAM
