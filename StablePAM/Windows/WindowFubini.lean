import StablePAM.Moments.Medium
import StablePAM.Solution.Model

/-! Spatial Fubini for the positive-lower-cutoff PAM (manuscript Lemma 3.1).
The signed integral is written as the atom integral minus the intensity integral.
Both terms are proved finite before taking real values. -/

open MeasureTheory ProbabilityTheory Set ENNReal Function

namespace StablePAM
namespace WindowFubini

variable {d : ℕ}

/-- Lebesgue measure on the box used for the spatial average. -/
noncomputable def boxMeasure (d : ℕ) (R : ℝ) : Measure (Fin d → ℝ) :=
  volume.restrict (Icc (fun _ => -R) (fun _ => R))

instance (d : ℕ) (R : ℝ) : IsFiniteMeasure (boxMeasure d R) where
  measure_univ_lt_top := by
    rw [boxMeasure, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top

/-- The window kernel at noise time and position, with terminal time t. -/
noncomputable def phi (W : Measure (Fin d → ℝ)) (t s : ℝ) (y : (Fin d → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, heat (t - s) x y ∂W

private lemma heat_meas (t : ℝ) :
    Measurable fun v : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) => heat (t - v.2.1) v.1 v.2.2 := by
  have H := (measurable_heat (d := d)).comp (by fun_prop : Measurable fun v : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) =>
    (t - v.2.1, v.1, v.2.2))
  exact H

lemma phi_meas (W : Measure (Fin d → ℝ)) [SFinite W] (t : ℝ) :
    Measurable fun q : ℝ × (Fin d → ℝ) => phi W t q.1 q.2 :=
  (heat_meas t).lintegral_prod_left'

/-- Integrand for the spatially averaged atom and intensity integrals.
The mark weight includes the coupling and the indicator of the retained marks. -/
noncomputable def integrand (W : Measure (Fin d → ℝ)) (t : ℝ) (w : ℝ → ℝ≥0∞)
    (u : ℝ × (Fin d → ℝ) → ℝ≥0∞) (p : Atom (Fin d → ℝ)) : ℝ≥0∞ :=
  if 0 < p.1 ∧ p.1 < t then w p.2.2 * (phi W t p.1 p.2.1 * u (p.1, p.2.1)) else 0

private lemma swap_atoms (W : Measure (Fin d → ℝ)) [SFinite W] (t : ℝ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {u : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hu : Measurable u)
    (m : Measure (Atom (Fin d → ℝ))) [SFinite m] :
    (∫⁻ x, ∫⁻ p, link heat w 0 (t, x) p * u (p.1, p.2.1) ∂m ∂W)
      = ∫⁻ p, integrand W t w u p ∂m := by
  have hm : Measurable fun v : (Fin d → ℝ) × Atom (Fin d → ℝ) =>
      link heat w 0 (t, v.1) v.2 * u (v.2.1, v.2.2.1) :=
    ((measurable_link heat w 0 measurable_heat hw).comp (by fun_prop : Measurable fun v : (Fin d → ℝ) × Atom (Fin d → ℝ) => ((t, v.1), v.2))).mul
      (hu.comp (by fun_prop : Measurable fun v : (Fin d → ℝ) × Atom (Fin d → ℝ) => (v.2.1, v.2.2.1)))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun p => ?_
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · have hh : Measurable fun x : Fin d → ℝ => heat (t - p.1) x p.2.1 := by
      have H := (measurable_heat (d := d)).comp (by fun_prop : Measurable fun x : Fin d → ℝ => (t - p.1, x, p.2.1))
      exact H
    simp only [link, integrand, hp, and_self, ite_true, mul_assoc, phi]
    rw [lintegral_const_mul _ (hh.mul_const _), lintegral_mul_const _ hh]
  · simp [link, integrand, hp]

private lemma point_comp {α t : ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {u : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hu : Measurable u) (x : Fin d → ℝ) :
    (∫⁻ p, link heat w 0 (t, x) p * u (p.1, p.2.1) ∂intensity d α) =
      (∫⁻ z, w z ∂levyMeasure α) *
        ∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t - s) x y * u (s, y) := by
  have hh : Measurable fun q : ℝ × (Fin d → ℝ) => heat (t - q.1) x q.2 := by
    have H := (measurable_heat (d := d)).comp (by fun_prop : Measurable fun q : ℝ × (Fin d → ℝ) => (t - q.1, x, q.2))
    exact H
  unfold intensity
  convert lintegral_intensity (lam := volume) (ν := levyMeasure α) w 0 hw (hh.mul hu) t using 1
  refine lintegral_congr fun p => ?_
  by_cases h : 0 < p.1 ∧ p.1 < t <;> simp [link, h, mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {U : (ℝ × (Fin d → ℝ)) → Ω → ℝ≥0∞}

private lemma measurable_integrand (W : Measure (Fin d → ℝ)) [SFinite W] {t : ℝ}
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hU : Measurable (uncurry U)) :
    Measurable fun v : Ω × Atom (Fin d → ℝ) =>
      integrand W t w (fun q => U q v.1) v.2 := by
  have hφ := phi_meas W t
  unfold integrand
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_Ioo.preimage (by fun_prop : Measurable fun v : Ω × Atom (Fin d → ℝ) => v.2.1)
  · exact (hw.comp (by fun_prop : Measurable fun v : Ω × Atom (Fin d → ℝ) => v.2.2.2)).mul
        ((hφ.comp (by fun_prop : Measurable fun v : Ω × Atom (Fin d → ℝ) => (v.2.1, v.2.2.1))).mul
          (hU.comp (by fun_prop : Measurable fun v : Ω × Atom (Fin d → ℝ) => ((v.2.1, v.2.2.1), v.1))))

/-- First moment of the compensator, after integrating over the spatial window. -/
lemma mean_comp (W : Measure (Fin d → ℝ)) [IsFiniteMeasure W] {t α : ℝ}
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hU : Measurable (uncurry U))
    (hmean : ∀ s y, 0 ≤ s → ∫⁻ ω, U (s, y) ω ∂P = 1) :
    (∫⁻ ω, ∫⁻ p, integrand W t w (fun q => U q ω) p ∂intensity d α ∂P) =
      (∫⁻ z, w z ∂levyMeasure α) * (volume (Ioo 0 t) * W univ) := by
  have hφ := phi_meas W t
  have hm := measurable_integrand (t := t) W hw hU
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have e : ∀ p : Atom (Fin d → ℝ), (∫⁻ ω, integrand W t w (fun q => U q ω) p ∂P) =
      if 0 < p.1 ∧ p.1 < t then w p.2.2 * phi W t p.1 p.2.1 else 0 := by
    intro p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · have hu : Measurable (U (p.1, p.2.1)) :=
        hU.comp (measurable_const.prodMk measurable_id)
      simp only [integrand, hp, and_self, ite_true]
      rw [lintegral_const_mul _ (hu.const_mul _), lintegral_const_mul _ hu, hmean _ _ hp.1.le,
        mul_one]
    · simp [integrand, hp]
  rw [lintegral_congr e, intensity, lintegral_intensity w 0 hw hφ t]
  congr 1
  have hy : ∀ s ∈ Ioo 0 t, (∫⁻ y, phi W t s y) = W univ := by
    intro s hs
    have hm' := (heat_meas (d := d) t).comp
      (by fun_prop : Measurable fun v : (Fin d → ℝ) × (Fin d → ℝ) => (v.2, (s, v.1)))
    unfold phi
    rw [lintegral_lintegral_swap (f := fun y x => heat (t - s) x y) hm'.aemeasurable]
    simp [heat_lintegral_eq_one (sub_pos.mpr hs.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hy, setLIntegral_const, mul_comm]

variable {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- Spatial integration of a cutoff mild equation. The two nonnegative terms on
the right are both finite almost surely, making their difference well defined. -/
theorem averaged_of_mild (W : Measure (Fin d → ℝ)) [IsFiniteMeasure W] {t α : ℝ} (ht : 0 ≤ t)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hweight : ∫⁻ z, w z ∂levyMeasure α ≠ ∞)
    (hU : Measurable (uncurry U)) (hmean : ∀ s y, 0 ≤ s → ∫⁻ ω, U (s, y) ω ∂P = 1)
    (hmild : ∀ ω x, U (t, x) ω +
        (∫⁻ z, w z ∂levyMeasure α) * ∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t - s) x y * U (s, y) ω =
        1 + ∫⁻ p, link heat w 0 (t, x) p * U (p.1, p.2.1) ω ∂(N ω)) :
    ∀ᵐ ω ∂P,
      let F := integrand W t w (fun q => U q ω)
      (∫⁻ p, F p ∂(N ω)) < ∞ ∧ (∫⁻ p, F p ∂intensity d α) < ∞ ∧
        (∫ x, (U (t, x) ω).toReal - 1 ∂W) =
          (∫⁻ p, F p ∂(N ω)).toReal - (∫⁻ p, F p ∂intensity d α).toReal := by
  have htx : Measurable fun v : Ω × (Fin d → ℝ) => U (t, v.2) v.1 :=
    hU.comp (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((t, v.2), v.1))
  have huavg : (∫⁻ ω, ∫⁻ x, U (t, x) ω ∂W ∂P) = W univ := by
    rw [lintegral_lintegral_swap htx.aemeasurable]
    simp [hmean _ _ ht]
  have hufin := ae_lt_top (μ := P) (htx.lintegral_prod_right' (ν := W))
    (huavg ▸ measure_ne_top W univ)
  have hcfin := ae_lt_top (μ := P) ((measurable_integrand (t := t) W hw hU).lintegral_prod_right' (ν := intensity d α))
    (by rw [mean_comp W hw hU hmean, Real.volume_Ioo]
        exact ENNReal.mul_ne_top hweight (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top W univ)))
  filter_upwards [hufin, hcfin] with ω huω hcω
  let u := fun q => U q ω
  have hu : Measurable u := hU.comp (measurable_id.prodMk measurable_const)
  have huₜ : Measurable fun x => u (t, x) := hu.comp (measurable_const.prodMk measurable_id)
  let A := fun (m : Measure (Atom (Fin d → ℝ))) (x : Fin d → ℝ) =>
    ∫⁻ p, link heat w 0 (t, x) p * u (p.1, p.2.1) ∂m
  have hpoint (x : Fin d → ℝ) : u (t, x) + A (intensity d α) x = 1 + A (N ω) x := by
    rw [show A (intensity d α) x = _ from point_comp hw hu x]
    exact hmild ω x
  have hbal := lintegral_congr (μ := W) hpoint
  rw [lintegral_add_left huₜ, lintegral_add_left measurable_const, lintegral_const,
    one_mul, show (∫⁻ x, A (intensity d α) x ∂W) = _ from swap_atoms W t hw hu _,
    show (∫⁻ x, A (N ω) x ∂W) = _ from swap_atoms W t hw hu _] at hbal
  have hsum := ENNReal.add_ne_top.mpr ⟨huω.ne, hcω.ne⟩
  rw [hbal] at hsum
  have hj := (ENNReal.add_ne_top.mp hsum).2
  refine ⟨hj.lt_top, hcω, ?_⟩
  have hreal := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add huω.ne hcω.ne, ENNReal.toReal_add (measure_ne_top W univ) hj] at hreal
  have hi := integrable_toReal_of_lintegral_ne_top huₜ.aemeasurable huω.ne
  rw [integral_sub hi (integrable_const _), integral_toReal huₜ.aemeasurable
    (ae_lt_top huₜ huω.ne), integral_const]
  simpa [Measure.real, u, smul_eq_mul] using (by linarith : (∫⁻ x, u (t, x) ∂W).toReal -
    (W univ).toReal = _)

/-- Lemma 3.1 for the band (a, b], with Lebesgue measure on [-R, R]^d. -/
theorem averaged_cutoffSol {α β a b t : ℝ} (R : ℝ)
    (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P,
      let F := integrand (boxMeasure d R) t (weight β a b) (cutoffSol α β a b (N ω))
      (∫⁻ p, F p ∂(N ω)) < ∞ ∧ (∫⁻ p, F p ∂intensity d α) < ∞ ∧
        (∫ x, (cutoffSol α β a b (N ω) (t, x)).toReal - 1 ∂boxMeasure d R) =
          (∫⁻ p, F p ∂(N ω)).toReal - (∫⁻ p, F p ∂intensity d α).toReal := by
  have hm := lintegral_weight hα hβ ha hab
  apply averaged_of_mild (U := fun q ω => cutoffSol α β a b (N ω) q)
    (boxMeasure d R) ht (measurable_weight β a b)
  · rw [hm]
    exact ENNReal.ofReal_ne_top
  · exact measurable_cutoffSol
  · exact fun _ y hs => lintegral_cutoffSol hM hα hβ ha hab hs y
  · intro ω x
    rw [hm]
    exact cutoffSol_mild hα hβ ha hab (N ω) ht x

/-- Lemma 3.1 for the upper tail (a, ∞). Only its first mark moment is needed. -/
theorem averaged_cutoffSolTop {α β a t : ℝ} (R : ℝ)
    (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    (ha : 0 < a) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P,
      let F := integrand (boxMeasure d R) t (weightTop β a) (cutoffSolTop α β a (N ω))
      (∫⁻ p, F p ∂(N ω)) < ∞ ∧ (∫⁻ p, F p ∂intensity d α) < ∞ ∧
        (∫ x, (cutoffSolTop α β a (N ω) (t, x)).toReal - 1 ∂boxMeasure d R) =
          (∫⁻ p, F p ∂(N ω)).toReal - (∫⁻ p, F p ∂intensity d α).toReal := by
  have hm := lintegral_weightTop hα hβ ha
  apply averaged_of_mild (U := fun q ω => cutoffSolTop α β a (N ω) q)
    (boxMeasure d R) ht (measurable_weightTop β a)
  · rw [hm]
    exact ENNReal.ofReal_ne_top
  · exact measurable_cutoffSolTop
  · exact fun _ y hs => lintegral_cutoffSolTop hM hα hβ ha hs y
  · intro ω x
    rw [hm]
    exact cutoffSolTop_mild hα hβ ha (N ω) ht x

end WindowFubini
end StablePAM
