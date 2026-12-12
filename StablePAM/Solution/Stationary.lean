/-
Stationarity in space of the cut-off solutions and of the solution of Theorem 2.4.

Let `N` satisfy the Mecke equation with intensity `dr dy ν_α(dz)`.  For points
`x_1, …, x_k ∈ ℝ^d`, a shift `h ∈ ℝ^d` and `t ≥ 0`:

* `map_cutoffSolTop_shift`: `(u_{(a,∞)}(t, x_j + h))_j` and `(u_{(a,∞)}(t, x_j))_j` have the
  same law;
* `map_solLimit_shift`: the same holds for the solution `u(t,x) = solLimit` of Theorem 2.4, for
  `1 < α < min(2, 1 + 2/d)`.  So `u(t,·)` is stationary.

Proof.  Shifting all atoms by `-h` (`shiftEquiv`) gives a random measure that satisfies the
Mecke equation with the same intensity (Lebesgue measure is translation invariant), and
`u_{(a,∞)}(t, x + h)` at `N` is `u_{(a,∞)}(t, x)` at the shifted measure (`cutoffSolTop_map_shift`).
The Mecke equation determines the law of the random measure (`PoissonRM/Uniqueness.lean`), so
the two vectors have the same law.  For `u`, the laws pass to the almost sure limit along the
levels `1/(k+1)` (`map_eq_of_tendsto`).
-/
import PoissonRM.Transport
import StablePAM.Solution.General

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

variable {d : ℕ}

/-! ### The shift of the atoms -/

/-- The shift `(r, y, z) ↦ (r, y + h, z)` of the atoms. -/
def shiftEquiv (h : Fin d → ℝ) : Atom (Fin d → ℝ) ≃ᵐ Atom (Fin d → ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodCongr (MeasurableEquiv.addRight h) (MeasurableEquiv.refl ℝ))

lemma shiftEquiv_apply (h : Fin d → ℝ) (p : Atom (Fin d → ℝ)) :
    shiftEquiv h p = (p.1, p.2.1 + h, p.2.2) := rfl

/-- The intensity `dr dy ν_α(dz)` is invariant under the shift. -/
lemma intensity_map_shift (α : ℝ) (h : Fin d → ℝ) :
    (intensity d α).map (shiftEquiv h) = intensity d α := by
  have e : (shiftEquiv h : Atom (Fin d → ℝ) → Atom (Fin d → ℝ))
      = Prod.map id (Prod.map (· + h) id) := rfl
  rw [e, intensity, ← Measure.map_prod_map _ _ measurable_id
      ((measurable_add_const h).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_add_const h) measurable_id, Measure.map_id,
    Measure.map_id, Measure.IsAddRightInvariant.map_add_right_eq_self]

/-- The heat kernel is invariant under the shift of both points. -/
lemma heat_add_right (t : ℝ) (x y h : Fin d → ℝ) : heat t x (y + h) = heat t (x - h) y := by
  unfold heat
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

variable (w : ℝ → ℝ≥0∞) (t₀ : ℝ)

lemma chain_map_shift (h : Fin d → ℝ) (m : Measure (Atom (Fin d → ℝ))) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) :
    chain heat w t₀ (fun _ => 1) (m.map (shiftEquiv h)) n q
      = chain heat w t₀ (fun _ => 1) m n (q.1, q.2 - h) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have e1 : chain heat w t₀ (fun _ => 1) (m.map (shiftEquiv h)) (n + 1) q
        = ∫⁻ p, link heat w t₀ q p
          * chain heat w t₀ (fun _ => 1) (m.map (shiftEquiv h)) n (p.1, p.2.1)
          ∂(m.map (shiftEquiv h)) := rfl
    have e2 : chain heat w t₀ (fun _ => 1) m (n + 1) (q.1, q.2 - h)
        = ∫⁻ p, link heat w t₀ (q.1, q.2 - h) p * chain heat w t₀ (fun _ => 1) m n (p.1, p.2.1)
          ∂m := rfl
    rw [e1, e2, lintegral_map_equiv _ (shiftEquiv h)]
    refine lintegral_congr fun p => ?_
    have e3 : link heat w t₀ q (shiftEquiv h p) = link heat w t₀ (q.1, q.2 - h) p := by
      rw [shiftEquiv_apply]
      unfold link
      by_cases hp : t₀ < p.1 ∧ p.1 < q.1
      · rw [ite_eq_left hp, ite_eq_left hp, heat_add_right]
      · rw [ite_eq_right hp, ite_eq_right hp]
    have e4 : chain heat w t₀ (fun _ => 1) (m.map (shiftEquiv h)) n
          ((shiftEquiv h p).1, (shiftEquiv h p).2.1)
        = chain heat w t₀ (fun _ => 1) m n (p.1, p.2.1) := by
      rw [ih, shiftEquiv_apply]
      simp only [add_sub_cancel_right]
    rw [e3, e4]

lemma sol_map_shift (h : Fin d → ℝ) (c : ℝ) (m : Measure (Atom (Fin d → ℝ)))
    (q : ℝ × (Fin d → ℝ)) :
    sol heat w t₀ (fun _ => 1) c (m.map (shiftEquiv h)) q
      = sol heat w t₀ (fun _ => 1) c m (q.1, q.2 - h) := by
  unfold sol
  simp_rw [chain_map_shift]

/-- **Covariance.**  `u_{(a,∞)}(t, x)` at the shifted configuration is `u_{(a,∞)}(t, x - h)`. -/
lemma cutoffSolTop_map_shift (α β a : ℝ) (h : Fin d → ℝ) (m : Measure (Atom (Fin d → ℝ)))
    (t : ℝ) (x : Fin d → ℝ) :
    cutoffSolTop α β a (m.map (shiftEquiv h)) (t, x) = cutoffSolTop α β a m (t, x - h) :=
  sol_map_shift _ _ h _ m (t, x)

/-! ### Stationarity of the cut-off solutions -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α β : ℝ}

instance (α : ℝ) : SigmaFinite (levyMeasure α) := by
  unfold levyMeasure
  infer_instance

instance (d : ℕ) (α : ℝ) : SigmaFinite (intensity d α) := by
  unfold intensity
  infer_instance

/-- **Stationarity of the cut-off solutions.**  `(u_{(a,∞)}(t, x_j + h))_j` and
`(u_{(a,∞)}(t, x_j))_j` have the same law. -/
theorem map_cutoffSolTop_shift (hM : SatisfiesMecke N P (intensity d α)) (a t : ℝ) {k : ℕ}
    (x : Fin k → Fin d → ℝ) (h : Fin d → ℝ) :
    P.map (fun ω j => (cutoffSolTop α β a (N ω) (t, x j + h)).toReal)
      = P.map (fun ω j => (cutoffSolTop α β a (N ω) (t, x j)).toReal) := by
  set μ := intensity d α with hμ
  have hM' : SatisfiesMecke (N.map (shiftEquiv (-h))) P μ := by
    have h1 := satisfiesMecke_map hM (shiftEquiv (-h))
    rwa [intensity_map_shift] at h1
  have hN' : ∀ ω, (N.map (shiftEquiv (-h))) ω = (N ω).map (shiftEquiv (-h)) := fun ω =>
    Kernel.map_apply N (shiftEquiv (-h)).measurable ω
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Measure (Atom (Fin d → ℝ)) → Fin k → ℝ, Φ = fun m j =>
      (cutoffSolTop α β a (finitize μ m) (t, x j)).toReal := ⟨_, rfl⟩
  have hΦm : Measurable Φ := by
    rw [hΦ]
    refine Measurable.of_eval fun j => ?_
    have h1 := (measurable_cutoffSolTop (N := finitize μ) (α := α) (β := β) (a := a)).comp
      (measurable_const.prodMk measurable_id :
        Measurable fun m : Measure (Atom (Fin d → ℝ)) => ((t, x j), m))
    exact h1.ennreal_toReal
  have hL : (fun ω j => (cutoffSolTop α β a (N ω) (t, x j + h)).toReal)
      =ᵐ[P] fun ω => Φ ((N.map (shiftEquiv (-h))) ω) := by
    filter_upwards [ae_finitize_eq hM'] with ω hω
    funext j
    rw [hΦ]
    simp only []
    rw [hω, hN', cutoffSolTop_map_shift, sub_neg_eq_add]
  have hR : (fun ω j => (cutoffSolTop α β a (N ω) (t, x j)).toReal)
      =ᵐ[P] fun ω => Φ (N ω) := by
    filter_upwards [ae_finitize_eq hM] with ω hω
    funext j
    rw [hΦ]
    simp only []
    rw [hω]
  rw [Measure.map_congr hL, Measure.map_congr hR]
  exact map_comp_eq_of_satisfiesMecke hM' hM hΦm

/-! ### Passing the law to the limit -/

/-- If `X_n → X` and `Y_n → Y` almost surely and `X_n`, `Y_n` have the same law for every `n`,
then `X` and `Y` have the same law. -/
theorem map_eq_of_tendsto {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ℕ → Ω → E} {X' Y' : Ω → E} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hX' : AEMeasurable X' P) (hY' : AEMeasurable Y' P)
    (hXl : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (X' ω)))
    (hYl : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω)))
    (heq : ∀ n, P.map (X n) = P.map (Y n)) : P.map X' = P.map Y' := by
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Continuous fun y => (f y : ℝ≥0∞) := ENNReal.continuous_coe.comp f.continuous
  have hfm : Measurable fun y => (f y : ℝ≥0∞) := hf.measurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y, (f y : ℝ) ≤ C := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : NNReal)).mp f.isBounded_range
    refine ⟨r, fun y => ?_⟩
    have h1 := hr (mem_range_self y)
    rw [Metric.mem_closedBall, NNReal.dist_eq] at h1
    simpa using h1
  have hb : ∀ y, (f y : ℝ≥0∞) ≤ ENNReal.ofReal C := fun y => by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hC y)
  have hfin : ∫⁻ _, ENNReal.ofReal C ∂P ≠ ∞ := by simp
  have lim : ∀ (Z : ℕ → Ω → E) (Z' : Ω → E), (∀ n, Measurable (Z n)) →
      (∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω))) →
      Tendsto (fun n => ∫⁻ ω, f (Z n ω) ∂P) atTop (𝓝 (∫⁻ ω, f (Z' ω) ∂P)) := by
    intro Z Z' hZ hZl
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal C)
      (fun n => hfm.comp (hZ n)) (fun n => Eventually.of_forall fun ω => hb _) hfin ?_
    filter_upwards [hZl] with ω hω
    exact (hf.tendsto _).comp hω
  have e : ∀ n, ∫⁻ ω, f (X n ω) ∂P = ∫⁻ ω, f (Y n ω) ∂P := fun n => by
    rw [← lintegral_map hfm (hX n), ← lintegral_map hfm (hY n), heq n]
  rw [lintegral_map' hfm.aemeasurable hX', lintegral_map' hfm.aemeasurable hY']
  have h1 := lim X X' hX hXl
  simp_rw [e] at h1
  exact tendsto_nhds_unique h1 (lim Y Y' hY hYl)

/-! ### Stationarity of the solution -/

variable [IsSFiniteKernel N]

/-- **Stationarity of the solution (Theorem 2.4).**  For `1 < α < 2`, `d (α - 1) / 2 < 1`,
`β ≥ 0`, `t ≥ 0`, points `x_1, …, x_k` and a shift `h`: `(u(t, x_j + h))_j` and `(u(t, x_j))_j`
have the same law, where `u = solLimit` is the limit of the cut-off solutions. -/
theorem map_solLimit_shift (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (x : Fin k → Fin d → ℝ) (h : Fin d → ℝ) :
    P.map (fun ω j => solLimit N α β P (t, x j + h) ω)
      = P.map (fun ω j => solLimit N α β P (t, x j) ω) := by
  have hconv : ∀ y : Fin k → Fin d → ℝ, ∀ᵐ ω ∂P, Tendsto
      (fun n => fun j => seqSolReal N α β invLevel (t, y j) n ω) atTop
      (𝓝 fun j => solLimit N α β P (t, y j) ω) := by
    intro y
    have hj : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => seqSolReal N α β invLevel (t, y j) n ω) atTop
        (𝓝 (solLimit N α β P (t, y j) ω)) :=
      ae_all_iff.mpr fun j => ae_tendsto_seqLimit hM hα hβ invLevel_pos invLevel_anti ht
    filter_upwards [hj] with ω hω
    exact tendsto_pi_nhds.mpr hω
  have hmeas : ∀ (y : Fin k → Fin d → ℝ) (n : ℕ),
      Measurable fun ω j => seqSolReal N α β invLevel (t, y j) n ω := fun y n =>
    Measurable.of_eval fun j => (measurable_seqSol N α β invLevel (t, y j) n).ennreal_toReal
  have haem : ∀ y : Fin k → Fin d → ℝ,
      AEMeasurable (fun ω j => solLimit N α β P (t, y j) ω) P := fun y =>
    AEMeasurable.of_eval fun j =>
      (integrable_seqLimit hM hα hβ invLevel_pos invLevel_anti ht).aemeasurable
  refine map_eq_of_tendsto (hmeas (fun j => x j + h)) (hmeas x) (haem _) (haem x)
    (hconv fun j => x j + h) (hconv x) fun n => ?_
  exact map_cutoffSolTop_shift hM (invLevel n) t x h

/-- **Stationarity, one point.**  `u(t, x + h)` and `u(t, x)` have the same law. -/
theorem map_solLimit_shift_one (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) (x h : Fin d → ℝ) :
    P.map (solLimit N α β P (t, x + h)) = P.map (solLimit N α β P (t, x)) := by
  have h1 := map_solLimit_shift hM hα hβ ht (fun _ : Fin 1 => x) h
  have hm : Measurable fun v : Fin 1 → ℝ => v 0 := measurable_pi_apply 0
  have haem : ∀ y : Fin d → ℝ, AEMeasurable (fun ω (_ : Fin 1) => solLimit N α β P (t, y) ω) P :=
    fun y => AEMeasurable.of_eval fun _ =>
      (integrable_seqLimit hM hα hβ invLevel_pos invLevel_anti ht).aemeasurable
  have e := congrArg (Measure.map fun v : Fin 1 → ℝ => v 0) h1
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (haem _),
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (haem _)] at e
  exact e

end StablePAM

#print axioms StablePAM.map_cutoffSolTop_shift
#print axioms StablePAM.map_solLimit_shift
#print axioms StablePAM.map_solLimit_shift_one
