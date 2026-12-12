import StablePAM.LargeMarks.MarkIndependence
import Mathlib.Probability.Independence.Basic

/-! Independence of the point-source kernels on disjoint open time intervals. -/
open MeasureTheory ProbabilityTheory Set ENNReal
namespace StablePAM
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
  {μ : Measure (Atom X)} [SigmaFinite μ]

/-- Restrictions to disjoint sets are independent as measure-valued random variables. -/
theorem indepFun_restrict_config (hN : SatisfiesMecke N P μ) {A B : Set (Atom X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    IndepFun (fun ω => (N ω).restrict A) (fun ω => (N ω).restrict B) P := by
  have ha := (measurable_restrict_measure hA).comp N.measurable
  have hb := (measurable_restrict_measure hB).comp N.measurable
  apply (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).mpr
  exact (map_pair_restrict_eq_independent hN hA hB hd).trans (Measure.map_prod_map P P ha hb).symm

private def timeInterval (a q : ℝ × X) : Set (Atom X) := Prod.fst ⁻¹' Ioo a.1 q.1

private lemma measurableSet_timeInterval (a q : ℝ × X) : MeasurableSet (timeInterval a q) :=
  measurableSet_Ioo.preimage measurable_fst

theorem sol_restrict_open_time (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (g : ℝ × X → ℝ≥0∞) (c : ℝ) (m : Measure (Atom X)) (s : ℝ) (q : ℝ × X) :
    sol ρ w s g c (m.restrict (Prod.fst ⁻¹' Ioo s q.1)) q = sol ρ w s g c m q := by
  have e (n : ℕ) : ∀ v : ℝ × X, v.1 ≤ q.1 →
      chain ρ w s g (m.restrict ((Prod.fst ⁻¹' Ioo s q.1 : Set (Atom X)))) n v =
      chain ρ w s g m n v := by
    induction n with
    | zero => intro v hv; rfl
    | succ n ih =>
      intro v hv
      simp only [chain,← lintegral_indicator (measurableSet_Ioo.preimage measurable_fst)]
      apply lintegral_congr
      intro z
      by_cases hz : s < z.1 ∧ z.1 < v.1
      · rw [indicator_of_mem (show z ∈ (Prod.fst ⁻¹' Ioo s q.1 : Set (Atom X)) from ⟨hz.1,hz.2.trans_le hv⟩),
          ih _ (hz.2.le.trans hv)]
      · by_cases hm : z ∈ (Prod.fst ⁻¹' Ioo s q.1 : Set (Atom X)) <;> simp [hm,link,hz]
  unfold sol
  simp only [e _ q le_rfl]

private lemma solK_timeInterval (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (c : ℝ) (m : Measure (Atom X)) (a q : ℝ × X) :
    solK ρ w c (m.restrict (timeInterval a q)) a q = solK ρ w c m a q :=
  sol_restrict_open_time ρ w _ c m a.1 q

attribute [local irreducible] solK finitize

/-- Applies to finite as well as infinite upper mark cutoffs. -/
theorem indepFun_solK_disjoint_times (hN : SatisfiesMecke N P μ)
    (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (hρ : Measurable fun p : ℝ × X × X => ρ p.1 p.2.1 p.2.2) (hw : Measurable w)
    (c : ℝ) (a q b r : ℝ × X) (hd : Disjoint (Ioo a.1 q.1) (Ioo b.1 r.1)) :
    IndepFun (fun ω => solK ρ w c (N ω) a q) (fun ω => solK ρ w c (N ω) b r) P := by
  let F := fun (l u : ℝ × X) (m : Measure (Atom X)) =>
    solK ρ w c (finitize (μ.restrict (timeInterval l u)) m) l u
  have hF (l u : ℝ × X) : Measurable (F l u) :=
    (measurable_solK_kernel ρ w hρ hw c (finitize (μ.restrict (timeInterval l u)))).comp
      (measurable_const.prodMk measurable_id : Measurable fun m : Measure (Atom X) => ((l,u),m))
  have he (l u : ℝ × X) : (fun ω => F l u ((N ω).restrict (timeInterval l u))) =ᵐ[P]
      fun ω => solK ρ w c (N ω) l u := by
    filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN (measurableSet_timeInterval l u))] with ω h
    simp only [Kernel.restrict_apply] at h
    simp only [F,h,solK_timeInterval]
  have h := indepFun_restrict_config hN (measurableSet_timeInterval a q) (measurableSet_timeInterval b r)
    (hd.preimage Prod.fst)
  exact (h.comp (hF a q) (hF b r)).congr (he a q) (he b r)
end StablePAM
