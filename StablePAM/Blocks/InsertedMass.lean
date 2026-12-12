import StablePAM.Windows.WindowFubini
import StablePAM.Moments.KernelMoment
import PoissonRM.Uniqueness

/-! Deterministic-time Section 4 observable and its response to one inserted atom. -/

open MeasureTheory ProbabilityTheory Set ENNReal
namespace StablePAM

section Chains
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)
  (hρ : Measurable fun v : ℝ × X × X => ρ v.1 v.2.1 v.2.2)
  (hw : Measurable w) (hg : Measurable g)

include hρ hw hg in
/-- Splitting the positive series at the inserted atom, including all possible lengths of
the chain following it. Strict time ordering excludes repeated use of the inserted atom. -/
theorem sol_insert_eq (c : ℝ) (m : Measure (Atom X)) [SFinite m] (p : Atom X)
    (hp : t₀ < p.1) (q : ℝ × X) (hpq : p.1 < q.1) :
    sol ρ w t₀ g c (m + Measure.dirac p) q = sol ρ w t₀ g c m q +
      w p.2.2 * sol ρ w t₀ g c m (p.1, p.2.1) * sol ρ w p.1 (kprof ρ p.1 p.2.1) c m q := by
  apply le_antisymm (sol_add_dirac_le ρ w t₀ g hρ hw hg c m p hp q hpq)
  let A := fun (n : Measure (Atom X)) (v : ℝ × X) => ∑' j, chain ρ w t₀ g n j v
  let B := fun j v => chain ρ w p.1 (kprof ρ p.1 p.2.1) m j v
  let D := w p.2.2 * A m (p.1, p.2.1)
  let proj := fun a : Atom X => (a.1, a.2.1)
  have hproj : Measurable proj := by dsimp [proj]; fun_prop
  have hmono (v : ℝ × X) : A m v ≤ A (m + Measure.dirac p) v := by
    apply tsum_le_tsum
    intro n
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      apply lintegral_mono' (Measure.le_add_right le_rfl)
      exact fun a => mul_le_mul_right (ih _) _
  have hrec (v : ℝ × X) (hv : p.1 < v.1) :
      A (m + Measure.dirac p) v = g v +
        (∫⁻ a, link ρ w t₀ v a * A (m + Measure.dirac p) (proj a) ∂m) +
        D * kprof ρ p.1 p.2.1 v := by
    rw [show A (m + Measure.dirac p) v = _ from tsum_chain_eq ρ w t₀ g hρ hw hg _ v,
      lintegral_add_measure, lintegral_dirac]
    simp only [chain_add_dirac ρ w t₀ g m p _ (p.1,p.2.1) le_rfl, link, hp, hv, and_self, ite_true]
    dsimp [proj, D, A, kprof]
    ring
  have hpart (n : ℕ) (v : ℝ × X) (hv : p.1 < v.1) :
      A m v + D * ∑ j ∈ Finset.range n, B j v ≤ A (m + Measure.dirac p) v := by
    induction n generalizing v with
    | zero => simpa using hmono v
    | succ n ih =>
      let L := link ρ w t₀ v
      let J := link ρ w p.1 v
      let f := fun a : Atom X => L a * A m (proj a)
      let k := fun a : Atom X => J a * ∑ j ∈ Finset.range n, B j (proj a)
      have hf : Measurable f := ((measurable_link ρ w t₀ hρ hw).comp
        (measurable_const.prodMk measurable_id)).mul
        ((Measurable.tsum fun j => measurable_chain ρ w t₀ g hρ hw hg m j).comp hproj)
      have hk : Measurable k := ((measurable_link ρ w p.1 hρ hw).comp
        (measurable_const.prodMk measurable_id)).mul (Finset.measurable_sum _ fun j _ =>
          (measurable_chain ρ w p.1 _ hρ hw (measurable_kprof ρ hρ _ _) m j).comp hproj)
      have hi : ∀ a, f a + D * k a ≤ L a * A (m + Measure.dirac p) (proj a) := by
        intro a
        by_cases ha : p.1 < a.1
        · have hJL : J a = L a := by
            dsimp [J, L, link]
            simp [ha, hp.trans ha]
          dsimp only [f, k]
          rw [hJL, mul_left_comm D, ← mul_add]
          exact mul_le_mul_right (ih (proj a) ha) _
        · have hJ : J a = 0 := ite_eq_right fun h => ha h.1
          simp only [f, k, hJ, zero_mul, mul_zero, add_zero]
          exact mul_le_mul_right (hmono _) _
      have hInt := lintegral_mono (μ := m) hi
      rw [lintegral_add_left hf, lintegral_const_mul D hk] at hInt
      rw [hrec v hv, show A m v = _ from tsum_chain_eq ρ w t₀ g hρ hw hg m v,
        show ∑ j ∈ Finset.range (n+1), B j v = _ from
          sum_range_chain_succ ρ w p.1 _ hρ hw (measurable_kprof ρ hρ _ _) m n v]
      change g v + (∫⁻ a, f a ∂m) + D * (kprof ρ p.1 p.2.1 v + ∫⁻ a, k a ∂m) ≤ _
      rw [mul_add]
      calc
        _ = (g v + ((∫⁻ a, f a ∂m) + D * ∫⁻ a, k a ∂m)) + D * kprof ρ p.1 p.2.1 v := by ac_rfl
        _ ≤ _ := by gcongr
  have hfull : A m q + D * (∑' j, B j q) ≤ A (m + Measure.dirac p) q := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup, ENNReal.add_iSup]
    exact iSup_le fun n => hpart n q hpq
  let e := fun τ : ℝ => ENNReal.ofReal (Real.exp (-(c * τ)))
  have hexp : e (q.1-t₀) = e (p.1-t₀) * e (q.1-p.1) := by
    unfold e
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  calc
    _ = e (q.1-t₀) * (A m q + D * ∑' j, B j q) := by
      change e (q.1-t₀) * A m q + w p.2.2 * (e (p.1-t₀) * A m (p.1,p.2.1)) *
        (e (q.1-p.1) * ∑' j, B j q) = _
      rw [mul_add]
      congr 1
      rw [hexp]
      dsimp only [D]
      ring
    _ ≤ _ := mul_le_mul_right hfull _
end Chains

namespace SectionFour
open WindowFubini
variable {d : ℕ}

noncomputable def heatWindow (R t s : ℝ) : Measure (Fin d → ℝ) :=
  if s = t then boxMeasure d R else volume.withDensity (phi (boxMeasure d R) t s)

instance (R t s : ℝ) : SFinite (heatWindow (d := d) R t s) := by unfold heatWindow; split <;> infer_instance

/-- Mass of the heat-smoothed window up to and including its terminal time. -/
theorem heatWindow_mass (R : ℝ) {t s : ℝ} (hs : s ≤ t) :
    heatWindow (d := d) R t s univ = boxMeasure d R univ := by
  rcases hs.lt_or_eq with hs | rfl
  swap
  · simp [heatWindow]
  rw [heatWindow, ite_eq_right hs.ne, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold phi
  have hh := (measurable_heat (d := d)).comp (by fun_prop :
    Measurable fun v : (Fin d → ℝ) × (Fin d → ℝ) => (t-s, v.2, v.1))
  rw [lintegral_lintegral_swap (f := fun y x => heat (t-s) x y) hh.aemeasurable]
  simp [heat_lintegral_eq_one (sub_pos.mpr hs)]

/-- Propagating the smoothed window at s backwards to r recovers the terminal window. -/
theorem heatWindow_semigroup (R : ℝ) {r s t : ℝ} (hrs : r < s) (hst : s ≤ t) (w : Fin d → ℝ) :
    phi (heatWindow R t s) s r w = phi (boxMeasure d R) t r w := by
  rcases hst.lt_or_eq with hst | rfl
  swap
  · simp [heatWindow]
  have hφ := (phi_meas (boxMeasure d R) t).comp
    (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (s,x))
  have hh (u : ℝ) (w : Fin d → ℝ) := (measurable_heat (d := d)).comp
    (by fun_prop : Measurable fun x : Fin d → ℝ => (u,x,w))
  rw [phi, heatWindow, ite_eq_right hst.ne, lintegral_withDensity_eq_lintegral_mul _ (f := phi (boxMeasure d R) t s)
    (g := fun x => heat (s-r) x w) hφ (hh _ _)]
  change (∫⁻ x, (∫⁻ y, heat (t-s) y x ∂boxMeasure d R) * heat (s-r) x w) = _
  have he (x : Fin d → ℝ) : (∫⁻ y, heat (t-s) y x ∂boxMeasure d R) * heat (s-r) x w =
      ∫⁻ y, heat (t-s) y x * heat (s-r) x w ∂boxMeasure d R :=
    (lintegral_mul_const _ (hh _ _)).symm
  simp_rw [he]
  have hprod := ((measurable_heat (d := d)).comp (by fun_prop :
    Measurable fun v : (Fin d → ℝ) × (Fin d → ℝ) => (t-s,v.2,v.1))).mul
    ((hh (s-r) w).comp measurable_fst)
  rw [lintegral_lintegral_swap (f := fun x y => heat (t-s) y x * heat (s-r) x w) hprod.aemeasurable]
  simp only [heat_chapman_kolmogorov (sub_pos.mpr hst) (sub_pos.mpr hrs),
    show t-s+(s-r) = t-r by ring, phi]

theorem phi_box_le_one (R : ℝ) {r t : ℝ} (hrt : r < t) (w : Fin d → ℝ) :
    phi (boxMeasure d R) t r w ≤ 1 := by
  calc
    _ ≤ ∫⁻ x, heat (t-r) x w := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 1 := by simp_rw [heat_comm (t-r) _ w]; exact heat_lintegral_eq_one (sub_pos.mpr hrt) w

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- The weighted-mass version of M at a deterministic time. The normalization includes 1/β
because cutoffSol already carries one factor of β per atom. -/
noncomputable def cutoffM (α β a b R t s : ℝ) (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  R ^ (-(d : ℝ)/α) / β *
    ((∫⁻ x, cutoffSol α β a b n (s,x) ∂heatWindow R t s).toReal -
      ((heatWindow (d := d) R t s) univ).toReal)

private theorem field_meas (N : Kernel Ω (Atom (Fin d → ℝ))) [IsSFiniteKernel N]
    (α β a b s : ℝ) : Measurable fun v : Ω × (Fin d → ℝ) => cutoffSol α β a b (N v.1) (s,v.2) := by
  have h := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((s,v.2),v.1))
  exact h

theorem measurable_cutoffM (α β a b R t s : ℝ) :
    Measurable fun ω => cutoffM α β a b R t s (N ω) := by
  unfold cutoffM
  exact measurable_const.mul (((field_meas N α β a b s).lintegral_prod_right').ennreal_toReal.sub
    measurable_const)

theorem measurable_cutoffM_insert (α β a b R t s : ℝ) :
    Measurable fun v : Atom (Fin d → ℝ) × Ω => cutoffM α β a b R t s (N v.2 + Measure.dirac v.1) := by
  let base : Kernel (Atom (Fin d → ℝ) × Ω) (Atom (Fin d → ℝ)) := N.comap (Prod.snd : Atom (Fin d → ℝ) × Ω → Ω) measurable_snd
  let added : Kernel (Atom (Fin d → ℝ) × Ω) (Atom (Fin d → ℝ)) := base + Kernel.deterministic (Prod.fst : Atom (Fin d → ℝ) × Ω → _) measurable_fst
  let _ : IsSFiniteKernel base := by unfold base; infer_instance
  let _ : IsSFiniteKernel added := by unfold added; infer_instance
  simpa only [added, base, add_apply, Kernel.comap_apply, Kernel.deterministic_apply] using
    measurable_cutoffM (N := added) α β a b R t s

variable {α β a b R t s : ℝ}

private theorem weighted_field_mean (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s)
    (W : Measure (Fin d → ℝ)) [SFinite W] :
    (∫⁻ ω, ∫⁻ x, cutoffSol α β a b (N ω) (s,x) ∂W ∂P) = W univ := by
  rw [lintegral_lintegral_swap (field_meas N α β a b s).aemeasurable]
  simp [lintegral_cutoffSol hM hα hβ ha hab hs]

/-- The two factors of the inserted contribution have the correct mixed mean. This uses
the Mecke weighted first moment for the future kernel conditional on the past field. -/
theorem cutoff_mixed_mean (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (w x : Fin d → ℝ) :
    ∫⁻ ω, cutoffSol α β a b (N ω) (r,w) * cutoffKernel α β a b (N ω) r w (s,x) ∂P =
      heat (s-r) x w := by
  let H := fun n => cutoffSol α β a b n (r,w)
  have hm := (field_meas N α β a b r).comp
    (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω,w))
  have hi := lintegral_mul_sol (lam := volume) (ν := levyMeasure α) heat (weight β a b) r (fun v => heat (v.1-r) v.2 w) hM
    isTransitionDensity_heat (measurable_weight _ _ _) (isHarmonic_heat r w)
    (mass_nonneg hα hβ ha hab) (lintegral_weight hα hβ ha hab) H hm
    (fun ω p hp => sol_add_dirac heat (weight β a b) 0 (fun _ => 1) _ (N ω) p (r,w) hp.le)
    (s,x) hrs
  rw [show (∫⁻ ω, H (N ω) ∂P) = 1 from lintegral_cutoffSol hM hα hβ ha hab hr w, one_mul] at hi
  exact hi

/-- The nonnegative spatial factor u(r,w) H_s(r,w) before the deterministic mark multiplier. -/
noncomputable def response (α β a b R t s : ℝ) (r : ℝ) (w : Fin d → ℝ)
    (n : Measure (Atom (Fin d → ℝ))) : ℝ≥0∞ :=
  ∫⁻ x, cutoffSol α β a b n (r,w) * cutoffKernel α β a b n r w (s,x) ∂heatWindow R t s

/-- The future Green kernel integrated against the observation window (the manuscript's H_s). -/
noncomputable def greenWindow (α β a b R t s r : ℝ) (w : Fin d → ℝ)
    (n : Measure (Atom (Fin d → ℝ))) : ℝ≥0∞ :=
  ∫⁻ x, cutoffKernel α β a b n r w (s,x) ∂heatWindow R t s

theorem response_factor (n : Measure (Atom (Fin d → ℝ))) [SFinite n] (r : ℝ) (w : Fin d → ℝ) :
    response α β a b R t s r w n = cutoffSol α β a b n (r,w) * greenWindow α β a b R t s r w n := by
  have h := (measurable_cutoffKernel (N := Kernel.const Unit n) (α := α) (β := β) (a := a)
    (b := b) r w).comp (by fun_prop : Measurable fun x : Fin d → ℝ => ((s,x),()))
  unfold response greenWindow
  exact lintegral_const_mul _ (by simpa only [Function.comp_def,Kernel.const_apply] using h)

theorem greenWindow_mean (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hrs : r < s) (hst : s ≤ t) (w : Fin d → ℝ) :
    ∫⁻ ω, greenWindow α β a b R t s r w (N ω) ∂P = phi (boxMeasure d R) t r w := by
  have hm := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := b) r w).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((s,v.2),v.1))
  unfold greenWindow
  rw [lintegral_lintegral_swap (f := fun ω x => cutoffKernel α β a b (N ω) r w (s,x)) hm.aemeasurable]
  simp_rw [lintegral_cutoffKernel hN hα hβ ha hab hrs.le]
  exact heatWindow_semigroup R hrs hst w

private theorem response_meas_joint (r : ℝ) (w : Fin d → ℝ) :
    Measurable fun v : Ω × (Fin d → ℝ) =>
      cutoffSol α β a b (N v.1) (r,w) * cutoffKernel α β a b (N v.1) r w (s,v.2) := by
  have hu := (field_meas N α β a b r).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => (v.1,w))
  have hk := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := b) r w).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((s,v.2),v.1))
  exact hu.mul hk

theorem response_mean (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hst : s ≤ t) (w : Fin d → ℝ) :
    ∫⁻ ω, response α β a b R t s r w (N ω) ∂P = phi (boxMeasure d R) t r w := by
  unfold response
  rw [lintegral_lintegral_swap (response_meas_joint (N := N) r w).aemeasurable]
  simp_rw [cutoff_mixed_mean hM hα hβ ha hab hr hrs.le]
  exact heatWindow_semigroup R hrs hst w

/-- Exact add-one identity, nonnegativity, integrability, and the mean of the increment
of the deterministic-time version. These conclusions hold for each fixed interior point. -/
theorem cutoffM_add_one (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (p : Atom (Fin d → ℝ)) (hr : 0 < p.1) (hrs : p.1 < s) (hst : s ≤ t) (hz : p.2.2 ∈ Ioc a b) :
    let D := fun ω => cutoffM α β a b R t s (N ω + Measure.dirac p) - cutoffM α β a b R t s (N ω)
    (∀ᵐ ω ∂P, D ω = R ^ (-(d : ℝ)/α) * p.2.2 * (response α β a b R t s p.1 p.2.1 (N ω)).toReal) ∧
      (∀ᵐ ω ∂P, 0 ≤ D ω) ∧ Integrable D P ∧
      (∫ ω, D ω ∂P) = R ^ (-(d : ℝ)/α) * p.2.2 * (phi (boxMeasure d R) t p.1 p.2.1).toReal ∧
      (∫ ω, D ω ∂P) ≤ R ^ (-(d : ℝ)/α) * p.2.2 := by
  let W := heatWindow (d := d) R t s
  let U := fun (n : Measure (Atom (Fin d → ℝ))) => ∫⁻ x, cutoffSol α β a b n (s,x) ∂W
  let H := fun ω => response α β a b R t s p.1 p.2.1 (N ω)
  let D := fun ω => cutoffM α β a b R t s (N ω + Measure.dirac p) - cutoffM α β a b R t s (N ω)
  let k := R ^ (-(d : ℝ)/α) * p.2.2
  have hk : 0 ≤ k := mul_nonneg (Real.rpow_nonneg hR.le _) (ha.trans hz.1).le
  have hw : weight β a b p.2.2 = ENNReal.ofReal (β * p.2.2) := indicator_of_mem hz _
  have hφ := phi_box_le_one R (hrs.trans_le hst) p.2.1
  have hφfin := hφ.trans_lt ENNReal.one_lt_top
  have hHm : Measurable H := (response_meas_joint (N := N) p.1 p.2.1).lintegral_prod_right'
  have hH : ∫⁻ ω, H ω ∂P = _ := response_mean hM hα hβ.le ha hab hr.le hrs hst p.2.1
  have hHfin := (hH.trans_lt hφfin).ne
  have hUm : Measurable fun ω => U (N ω) := (field_meas N α β a b s).lintegral_prod_right'
  have hUfin : (∫⁻ ω, U (N ω) ∂P) ≠ ∞ := by
    rw [show (∫⁻ ω, U (N ω) ∂P) = W univ from weighted_field_mean hM hα hβ.le ha hab
      (hr.trans hrs).le W, heatWindow_mass R hst]
    exact measure_ne_top _ _
  have hid (ω : Ω) : U (N ω + Measure.dirac p) = U (N ω) + weight β a b p.2.2 * H ω := by
    have hx (x : Fin d → ℝ) := sol_insert_eq heat (weight β a b) 0 (fun _ => 1)
      measurable_heat (measurable_weight _ _ _) measurable_const (mass α β a b) (N ω) p hr (s,x) hrs
    have he (x : Fin d → ℝ) : cutoffSol α β a b (N ω + Measure.dirac p) (s,x) =
        cutoffSol α β a b (N ω) (s,x) + weight β a b p.2.2 *
          (cutoffSol α β a b (N ω) (p.1,p.2.1) * cutoffKernel α β a b (N ω) p.1 p.2.1 (s,x)) := by
      rw [← mul_assoc]
      exact hx x
    have hu := (field_meas N α β a b s).comp
      (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (ω,x))
    have hm := (response_meas_joint (N := N) (α := α) (β := β) (a := a) (b := b) (s := s) p.1 p.2.1).comp
      (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (ω,x))
    change (∫⁻ x, cutoffSol α β a b (N ω + Measure.dirac p) (s,x) ∂W) = _
    simp_rw [he]
    exact (lintegral_add_left hu _).trans (congrArg (U (N ω) + ·) (lintegral_const_mul _ hm))
  have heq : D =ᵐ[P] fun ω => k * (H ω).toReal := by
    filter_upwards [ae_lt_top hUm hUfin, ae_lt_top hHm hHfin] with ω hu hv
    change R ^ (-(d : ℝ)/α) / β * ((U (N ω + Measure.dirac p)).toReal - (W univ).toReal) -
      R ^ (-(d : ℝ)/α) / β * ((U (N ω)).toReal - (W univ).toReal) = _
    rw [hid, hw, ENNReal.toReal_add hu.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hβ.le (ha.trans hz.1).le)]
    dsimp only [k]
    field_simp [hβ.ne']
    ring
  have hmean : (∫ ω, D ω ∂P) = k * (phi (boxMeasure d R) t p.1 p.2.1).toReal := by
    rw [integral_congr_ae heq, integral_const_mul, integral_toReal hHm.aemeasurable (ae_lt_top hHm hHfin), hH]
  refine ⟨heq, heq.mono (fun ω h => (mul_nonneg hk ENNReal.toReal_nonneg).trans_eq h.symm),
    ((integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hHfin).const_mul k).congr heq.symm,
    hmean, ?_⟩
  change (∫ ω, D ω ∂P) ≤ k
  rw [hmean]
  exact mul_le_of_le_one_right hk (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hφ)

/-- An integrable version at every deterministic time, from the unit mean of the cutoff field. -/
theorem cutoffM_integrable (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => cutoffM α β a b R t s (N ω)) P := by
  let W := heatWindow (d := d) R t s
  have hm := (field_meas N α β a b s).lintegral_prod_right' (ν := W)
  have hf := weighted_field_mean hM hα hβ ha hab hs W
  rw [show W univ = _ from heatWindow_mass R hst] at hf
  exact ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (hf.trans_lt (measure_lt_top _ _)).ne).sub (integrable_const _)).const_mul _

/-- Integrand on (0,s], with terminal window at t. The outer normalization cancels β in weight. -/
noncomputable def stoppedWeight (α β a b R t s : ℝ) (n : Measure (Atom (Fin d → ℝ)))
    (p : Atom (Fin d → ℝ)) : ℝ≥0∞ :=
  if p.1 ∈ Ioc 0 s then weight β a b p.2.2 *
    (phi (boxMeasure d R) t p.1 p.2.1 * cutoffSol α β a b n (p.1,p.2.1)) else 0

noncomputable def compensatedM (α β a b R t s : ℝ) (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  let F := stoppedWeight α β a b R t s n
  R ^ (-(d : ℝ)/α) / β * ((∫⁻ p, F p ∂n).toReal - (∫⁻ p, F p ∂intensity d α).toReal)

theorem time_slice_null (α s : ℝ) :
    intensity d α {p : Atom (Fin d → ℝ) | p.1 = s} = 0 := by
  rw [show {p : Atom (Fin d → ℝ) | p.1 = s} = ({s} : Set ℝ) ×ˢ univ by ext p; simp]
  simp [intensity, Measure.prod_prod]

/-- At fixed deterministic s, the spatial version agrees with the compensated integral
on (0,s]. Both the atom and intensity integrals are finite before taking real values. -/
theorem cutoffM_eq_compensated (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, let F := stoppedWeight α β a b R t s (N ω)
      (∫⁻ p, F p ∂N ω) < ∞ ∧ (∫⁻ p, F p ∂intensity d α) < ∞ ∧
      cutoffM α β a b R t s (N ω) = compensatedM α β a b R t s (N ω) := by
  let W := heatWindow (d := d) R t s
  let _ : IsFiniteMeasure W := ⟨by rw [show W univ = _ from heatWindow_mass R hst]; exact measure_lt_top _ _⟩
  have hw := lintegral_weight hα hβ ha hab
  have hav := averaged_of_mild (U := fun q ω => cutoffSol α β a b (N ω) q)
    W (α := α) hs (measurable_weight β a b) (hw.trans_ne ENNReal.ofReal_ne_top)
    measurable_cutoffSol (fun r x hr => lintegral_cutoffSol hM hα hβ ha hab hr x)
    (fun ω x => by rw [hw]; exact cutoffSol_mild hα hβ ha hab (N ω) hs x)
  let S := {p : Atom (Fin d → ℝ) | p.1 = s}
  have hS : MeasurableSet S := (measurableSet_singleton s).preimage measurable_fst
  have hcount := ProbabilityTheory.lintegral_count hM hS
  rw [show intensity d α S = 0 from time_slice_null α s, zero_mul] at hcount
  have hnull := (lintegral_eq_zero_iff (Kernel.measurable_coe N hS)).mp hcount
  have hfin := ae_lt_top ((field_meas N α β a b s).lintegral_prod_right' (ν := W))
    ((weighted_field_mean hM hα hβ ha hab hs W).trans_lt (measure_lt_top _ _)).ne
  filter_upwards [hav, hnull, hfin] with ω he hn hu
  let g := integrand W s (weight β a b) (cutoffSol α β a b (N ω))
  let f := stoppedWeight α β a b R t s (N ω)
  have hequal (n : Measure (Atom (Fin d → ℝ))) (hn : n S = 0) : g =ᵐ[n] f := by
    filter_upwards [show ∀ᵐ p ∂n, p ∉ S from ae_iff.mpr (by simpa using hn)] with p hp
    change p.1 ≠ s at hp
    by_cases hr : p.1 ∈ Ioc 0 s
    · have hh := lt_of_le_of_ne hr.2 hp
      simp [g, f, integrand, stoppedWeight, hr, hr.1, hh, W, heatWindow_semigroup R hh hst]
    · have hh : ¬ (0 < p.1 ∧ p.1 < s) := fun h => hr ⟨h.1,h.2.le⟩
      simp [g, f, integrand, stoppedWeight, hr, hh]
  have hn' := lintegral_congr_ae (hequal (N ω) hn)
  have hi' := lintegral_congr_ae (hequal (intensity d α) (time_slice_null α s))
  obtain ⟨hf, hi, he⟩ := he
  refine ⟨hn' ▸ hf, hi' ▸ hi, ?_⟩
  have hm := (field_meas N α β a b s).comp
    (measurable_const.prodMk measurable_id : Measurable fun x : Fin d → ℝ => (ω,x))
  change Measurable (fun x => cutoffSol α β a b (N ω) (s,x)) at hm
  have hreal := integral_toReal hm.aemeasurable (ae_lt_top hm hu.ne)
  change (∫ x, (cutoffSol α β a b (N ω) (s,x)).toReal - 1 ∂W) =
    (∫⁻ p, g p ∂N ω).toReal - (∫⁻ p, g p ∂intensity d α).toReal at he
  rw [integral_sub (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hu.ne)
    (integrable_const _), hreal, integral_const, smul_eq_mul, mul_one, hn', hi'] at he
  exact congrArg (R ^ (-(d : ℝ)/α) / β * ·) he

end SectionFour
end StablePAM
