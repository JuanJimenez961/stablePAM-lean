/-
Theorem 2.4 of the manuscript for a general noise: convergence of the cut-off solutions
`u_{(a,∞)}(t,x)` in `L¹` as `a ↓ 0`.

Setting: a probability space `(Ω, P)` and a random measure `N` on `ℝ × ℝ^d × ℝ` that satisfies
the Mecke equation with intensity `dr dy ν_α(dz)` (`SatisfiesMecke N P (intensity d α)`), with
`1 < α < 2`, `d (α - 1) / 2 < 1`, `β ≥ 0`.  No product structure of `Ω` is used.

Main results:
* `setLIntegral_cutoffSolTop_eq`: for `0 < a ≤ a'` and an event `{N ∈ S}` that does not change
  when an atom with mark `≤ a'` is added, `E[u_{(a,∞)}(t,x); N ∈ S] = E[u_{(a',∞)}(t,x); N ∈ S]`
  (martingale property in the cut-off level);
* `martingale_seqSol`, `uniformIntegrable_seqSolReal`, `tendsto_seqSol`: along levels
  `b 0 ≥ b 1 ≥ … > 0`, `u_{(b_k,∞)}(t,x)` is a uniformly integrable martingale and converges
  almost surely and in `L¹`;
* `tendsto_cutoffSolTop`: `u_{(a,∞)}(t,x) → u(t,x)` in `L¹` as `a ↓ 0` over all real `a`, where
  `u(t,x) = solLimit` is integrable, nonnegative and has mean one;
* `seqLimit_ae_eq_solLimit`: the almost sure limit along any levels `b k ↓ 0` is `u(t,x)`;
* `exists_solution`: existence of a probability space, a noise and `u` with these properties.
-/
import StablePAM.Moments.MarkSplit
import StablePAM.Moments.Moment218

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

/-! ### Restriction to the marks larger than `a` -/

section Restrict

variable {X : Type*} [MeasurableSpace X]

lemma restrict_markSet_Ioi_add {a a' : ℝ} (h : a ≤ a') (m : Measure (Atom X)) :
    m.restrict (markSet (Ioi a')) + m.restrict (markSet (Ioc a a'))
      = m.restrict (markSet (Ioi a)) := by
  have hd : Disjoint (markSet (X := X) (Ioi a')) (markSet (Ioc a a')) :=
    Set.disjoint_left.mpr fun p hp hp' => not_le.mpr hp hp'.2
  rw [← Measure.restrict_union hd (measurableSet_markSet measurableSet_Ioc)]
  congr 1
  ext p
  simp only [markSet, mem_union, mem_ofPred_eq, mem_Ioi, mem_Ioc]
  constructor
  · rintro (h1 | h1)
    · exact lt_of_le_of_lt h h1
    · exact h1.1
  · intro h1
    rcases le_or_gt p.2.2 a' with h2 | h2
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl h2

end Restrict

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- The weight `β z` of an atom with mark `z`. -/
noncomputable def weightAll (β : ℝ) (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (β * z)

lemma measurable_weightAll (β : ℝ) : Measurable (weightAll β) := by
  unfold weightAll
  fun_prop

/-- `u_{(a,∞)}` is the solution with weight `β z`, at the atoms with marks `> a`. -/
lemma cutoffSolTop_eq_restrict (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ)))
    (q : ℝ × (Fin d → ℝ)) :
    cutoffSolTop α β a m q = sol heat (weightAll β) 0 (fun _ => 1) (massTop α β a)
      (m.restrict (markSet (Ioi a))) q := by
  rw [← sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioi]
  rfl

/-- An atom with mark `≤ a` does not change `u_{(a,∞)}`. -/
lemma cutoffSolTop_add_dirac (α β : ℝ) {a : ℝ} (m : Measure (Atom (Fin d → ℝ)))
    {p : Atom (Fin d → ℝ)} (hp : p.2.2 ≤ a) (q : ℝ × (Fin d → ℝ)) :
    cutoffSolTop α β a (m + Measure.dirac p) q = cutoffSolTop α β a m q := by
  rw [cutoffSolTop_eq_restrict, cutoffSolTop_eq_restrict,
    restrict_add_dirac_of_notMem (measurableSet_markSet measurableSet_Ioi) _
      (fun h => not_lt.mpr hp h)]

omit [IsProbabilityMeasure P] in
lemma measurable_cutoffSolTop_at (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Measurable fun ω : Ω => cutoffSolTop α β a (N ω) q := by
  have h := (measurable_cutoffSolTop (N := N) (α := α) (β := β) (a := a)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
  exact h

/-! ### The martingale property in the cut-off level -/

/-- For `0 < a ≤ a'` and a weight `H(N)` that does not change when an atom with mark `≤ a'` is
added: `E[H(N) u_{(a,∞)}(t,x)] ≤ E[H(N) u_{(a',∞)}(t,x)]`. -/
theorem lintegral_mul_cutoffSolTop_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {a a' : ℝ} (ha : 0 < a) (haa : a ≤ a')
    (H : Measure (Atom (Fin d → ℝ)) → ℝ≥0∞) (hH : Measurable fun ω => H (N ω))
    (hinv : ∀ ω p, p.2.2 ≤ a' → H (N ω + Measure.dirac p) = H (N ω)) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    ∫⁻ ω, H (N ω) * cutoffSolTop α β a (N ω) q ∂P
      ≤ ∫⁻ ω, H (N ω) * cutoffSolTop α β a' (N ω) q ∂P := by
  have hMo : MeckeOn (afterSet (Ioc a a') 0) N (P.withDensity fun ω => H (N ω))
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))) :=
    (meckeOn_of_satisfiesMecke hM _).withDensity H hH (fun ω p hp => hinv ω p hp.1.2)
  have hC : ∫⁻ z in Ioc a a', weightAll β z ∂(levyMeasure α)
      = ENNReal.ofReal (mass α β a a') := by
    rw [← lintegral_indicator measurableSet_Ioc]
    exact lintegral_weight hα hβ ha haa
  have h := lintegral_sol_restrict_add_le heat (weightAll β) 0 (fun _ => 1)
    (measurableSet_markSet (X := Fin d → ℝ) (measurableSet_Ioi (a := a')))
    (measurableSet_Ioc (a := a) (b := a')) (fun p hp hp' => not_le.mpr hp hp'.2) hMo
    isTransitionDensity_heat (measurable_weightAll β) (isHarmonic_one 0) (massTop α β a')
    (mass_nonneg hα hβ ha haa) hC q hq
  have hmass : massTop α β a' + mass α β a a' = massTop α β a := by
    rw [add_comm]
    exact mass_add_massTop α β a a'
  simp_rw [restrict_markSet_Ioi_add haa, hmass, ← cutoffSolTop_eq_restrict] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hH (measurable_cutoffSolTop_at α β a q),
    lintegral_withDensity_eq_lintegral_mul _ hH (measurable_cutoffSolTop_at α β a' q)] at h
  exact h

/-- **Martingale property in the cut-off level.**  For `0 < a ≤ a'` and an event `{N ∈ S}`
that does not change when an atom with mark `≤ a'` is added,
`E[u_{(a,∞)}(t,x); N ∈ S] = E[u_{(a',∞)}(t,x); N ∈ S]`. -/
theorem setLIntegral_cutoffSolTop_eq (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {a a' : ℝ} (ha : 0 < a) (haa : a ≤ a')
    (S : Set (Measure (Atom (Fin d → ℝ)))) (hS : MeasurableSet {ω | N ω ∈ S})
    (hinv : ∀ ω p, p.2.2 ≤ a' → (N ω + Measure.dirac p ∈ S ↔ N ω ∈ S))
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a (N ω) q ∂P
      = ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a' (N ω) q ∂P := by
  have key : ∀ S : Set (Measure (Atom (Fin d → ℝ))), MeasurableSet {ω | N ω ∈ S} →
      (∀ ω p, p.2.2 ≤ a' → (N ω + Measure.dirac p ∈ S ↔ N ω ∈ S)) →
      ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a (N ω) q ∂P
        ≤ ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a' (N ω) q ∂P := by
    intro S hS hinv
    have e : ∀ c : ℝ, ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β c (N ω) q ∂P
        = ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) (N ω) * cutoffSolTop α β c (N ω) q ∂P := by
      intro c
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun ω => ?_
      by_cases hω : N ω ∈ S
      · rw [indicator_of_mem (show ω ∈ {ω | N ω ∈ S} from hω), indicator_of_mem hω, one_mul]
      · rw [indicator_of_notMem (show ω ∉ {ω | N ω ∈ S} from hω), indicator_of_notMem hω,
          zero_mul]
    rw [e a, e a']
    refine lintegral_mul_cutoffSolTop_le hM hα hβ ha haa
      (fun n => S.indicator (fun _ => (1 : ℝ≥0∞)) n) ?_ ?_ q hq
    · have e2 : (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) (N ω))
          = {ω | N ω ∈ S}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω
        by_cases hω : N ω ∈ S
        · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ {ω | N ω ∈ S} from hω)]
        · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ {ω | N ω ∈ S} from hω)]
      rw [e2]
      exact measurable_const.indicator hS
    · intro ω p hp
      by_cases hω : N ω ∈ S
      · rw [indicator_of_mem ((hinv ω p hp).mpr hω), indicator_of_mem hω]
      · rw [indicator_of_notMem (fun h => hω ((hinv ω p hp).mp h)), indicator_of_notMem hω]
  have hx := key S hS hinv
  have hy := key Sᶜ hS.compl (fun ω p hp => not_congr (hinv ω p hp))
  have hsum : ∀ c : ℝ, 0 < c → ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β c (N ω) q ∂P
      + ∫⁻ ω in {ω | N ω ∈ Sᶜ}, cutoffSolTop α β c (N ω) q ∂P = 1 := by
    intro c hc
    have h1 : ∫⁻ ω, cutoffSolTop α β c (N ω) q ∂P = 1 :=
      lintegral_cutoffSolTop hM hα hβ hc hq q.2
    have h2 := lintegral_add_compl (μ := P) (fun ω => cutoffSolTop α β c (N ω) q) hS
    rw [h1] at h2
    exact h2
  have hyne : ∫⁻ ω in {ω | N ω ∈ Sᶜ}, cutoffSolTop α β a (N ω) q ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (hsum a ha).le)
  refine le_antisymm hx (ENNReal.le_of_add_le_add_right hyne ?_)
  calc ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a' (N ω) q ∂P
        + ∫⁻ ω in {ω | N ω ∈ Sᶜ}, cutoffSolTop α β a (N ω) q ∂P
      ≤ ∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a' (N ω) q ∂P
        + ∫⁻ ω in {ω | N ω ∈ Sᶜ}, cutoffSolTop α β a' (N ω) q ∂P := add_le_add le_rfl hy
    _ = 1 := hsum a' (ha.trans_le haa)
    _ = _ := (hsum a ha).symm

/-! ### Cut-off levels `b 0 ≥ b 1 ≥ … > 0` -/

section Sequence

variable (N) (α β) (b : ℕ → ℝ) (q : ℝ × (Fin d → ℝ))

/-- `u_{(b_k,∞)}(t,x)`, with values in `[0,∞]`. -/
noncomputable def seqSol (k : ℕ) (ω : Ω) : ℝ≥0∞ := cutoffSolTop α β (b k) (N ω) q

/-- `u_{(b_k,∞)}(t,x)` as a real random variable. -/
noncomputable def seqSolReal (k : ℕ) (ω : Ω) : ℝ := (seqSol N α β b q k ω).toReal

/-- The vector `(u_{(b_0,∞)}(t,x), …, u_{(b_k,∞)}(t,x), u_{(b_k,∞)}(t,x), …)`. -/
noncomputable def seqTraj (k : ℕ) (ω : Ω) : ℕ → ℝ≥0∞ := fun j => seqSol N α β b q (min j k) ω

omit [IsProbabilityMeasure P] in
lemma measurable_seqSol (k : ℕ) : Measurable (seqSol N α β b q k) :=
  measurable_cutoffSolTop_at α β (b k) q

omit [IsProbabilityMeasure P] in
lemma measurable_seqTraj (k : ℕ) : Measurable (seqTraj N α β b q k) :=
  measurable_pi_iff.mpr fun j => measurable_seqSol N α β b q (min j k)

/-- The filtration generated by `u_{(b_0,∞)}(t,x), …, u_{(b_k,∞)}(t,x)`. -/
noncomputable def seqFiltration : Filtration ℕ (‹MeasurableSpace Ω›) where
  seq k := MeasurableSpace.comap (seqTraj N α β b q k) MeasurableSpace.pi
  mono' := monotone_nat_of_le_succ fun k => by
    have e : seqTraj N α β b q k
        = (fun (x : ℕ → ℝ≥0∞) (j : ℕ) => x (min j k)) ∘ seqTraj N α β b q (k + 1) := by
      funext ω j
      simp only [seqTraj, Function.comp_apply]
      rw [min_assoc, min_eq_left (Nat.le_succ k)]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.comap_le (measurable_pi_iff.mpr fun j => measurable_pi_apply _))
  le' k := (measurable_seqTraj N α β b q k).comap_le

omit [IsProbabilityMeasure P] in
lemma measurable_seqSol_filtration (k : ℕ) :
    Measurable[seqFiltration N α β b q k] (seqSol N α β b q k) := by
  have e : seqSol N α β b q k = (fun x : ℕ → ℝ≥0∞ => x k) ∘ seqTraj N α β b q k := by
    funext ω
    simp only [seqTraj, Function.comp_apply, min_self]
  rw [e]
  exact (measurable_pi_apply k).comp (comap_measurable (seqTraj N α β b q k))

variable {N α β b q}

lemma lintegral_seqSol (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    (hb : ∀ k, 0 < b k) (hq : 0 ≤ q.1) (k : ℕ) : ∫⁻ ω, seqSol N α β b q k ω ∂P = 1 :=
  lintegral_cutoffSolTop hM hα hβ (hb k) hq q.2

lemma integrable_seqSolReal (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    (hb : ∀ k, 0 < b k) (hq : 0 ≤ q.1) (k : ℕ) : Integrable (seqSolReal N α β b q k) P :=
  integrable_toReal_of_lintegral_ne_top (measurable_seqSol N α β b q k).aemeasurable
    (by rw [lintegral_seqSol hM hα hβ hb hq k]; exact ENNReal.one_ne_top)

lemma ae_seqSol_lt_top (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    (hb : ∀ k, 0 < b k) (hq : 0 ≤ q.1) (k : ℕ) : ∀ᵐ ω ∂P, seqSol N α β b q k ω < ∞ :=
  ae_lt_top (measurable_seqSol N α β b q k)
    (by rw [lintegral_seqSol hM hα hβ hb hq k]; exact ENNReal.one_ne_top)

/-- **Martingale in the cut-off level.**  `k ↦ u_{(b_k,∞)}(t,x)` is a martingale. -/
theorem martingale_seqSol (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    Martingale (seqSolReal N α β b q) (seqFiltration N α β b q) P := by
  have hadp : StronglyAdapted (seqFiltration N α β b q) (seqSolReal N α β b q) := fun k =>
    (ENNReal.measurable_toReal.comp (measurable_seqSol_filtration N α β b q k)).stronglyMeasurable
  have hint := integrable_seqSolReal (N := N) (b := b) (q := q) hM hα hβ hb hq
  have hfin := ae_seqSol_lt_top (N := N) (b := b) (q := q) hM hα hβ hb hq
  have hmono : Antitone b := antitone_nat_of_succ_le hanti
  refine martingale_nat hadp hint fun k => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq ((seqFiltration N α β b q).le k) (hint (k + 1))
    (fun s _ _ => (hint k).integrableOn) (fun s hs _ => ?_) (hadp k).aestronglyMeasurable
  have h1 : ∫ ω in s, seqSolReal N α β b q k ω ∂P
      = (∫⁻ ω in s, seqSol N α β b q k ω ∂P).toReal :=
    integral_toReal (measurable_seqSol N α β b q k).aemeasurable (ae_restrict_of_ae (hfin k))
  have h2 : ∫ ω in s, seqSolReal N α β b q (k + 1) ω ∂P
      = (∫⁻ ω in s, seqSol N α β b q (k + 1) ω ∂P).toReal :=
    integral_toReal (measurable_seqSol N α β b q (k + 1)).aemeasurable
      (ae_restrict_of_ae (hfin (k + 1)))
  rw [h1, h2]
  congr 1
  have hs' : MeasurableSet[MeasurableSpace.comap (seqTraj N α β b q k) MeasurableSpace.pi] s :=
    hs
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  have hS : MeasurableSet {ω | N ω ∈ {n : Measure (Atom (Fin d → ℝ)) |
      (fun j => cutoffSolTop α β (b (min j k)) n q) ∈ B}} :=
    (measurable_seqTraj N α β b q k) hB
  have hinv : ∀ (ω : Ω) (p : Atom (Fin d → ℝ)), p.2.2 ≤ b k →
      (N ω + Measure.dirac p ∈ {n : Measure (Atom (Fin d → ℝ)) |
          (fun j => cutoffSolTop α β (b (min j k)) n q) ∈ B}
        ↔ N ω ∈ {n : Measure (Atom (Fin d → ℝ)) |
          (fun j => cutoffSolTop α β (b (min j k)) n q) ∈ B}) := by
    intro ω p hp
    have e : (fun j => cutoffSolTop α β (b (min j k)) (N ω + Measure.dirac p) q)
        = fun j => cutoffSolTop α β (b (min j k)) (N ω) q :=
      funext fun j => cutoffSolTop_add_dirac α β (N ω)
        (hp.trans (hmono (min_le_right j k))) q
    simp only [mem_ofPred_eq, e]
  exact (setLIntegral_cutoffSolTop_eq hM hα hβ (hb (k + 1)) (hanti k) _ hS hinv q hq).symm

lemma iSup_eLpNorm_seqSolReal_lt_top (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k) (hq : 0 ≤ q.1) :
    ⨆ k, eLpNorm (seqSolReal N α β b q k) 1 P < ∞ := by
  refine lt_of_le_of_lt (iSup_le fun k => ?_) ENNReal.one_lt_top
  have hmeas : AEStronglyMeasurable (seqSolReal N α β b q k) P :=
    (measurable_seqSol N α β b q k).ennreal_toReal.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← lintegral_seqSol hM hα hβ hb hq k]
  refine lintegral_mono fun ω => ?_
  rw [seqSolReal, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- **Uniform integrability** of `k ↦ u_{(b_k,∞)}(t,x)`, for `1 < α < 2`, `d (α - 1) / 2 < 1`. -/
theorem uniformIntegrable_seqSolReal (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k)
    (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    UniformIntegrable (seqSolReal N α β b q) 1 P := by
  obtain ⟨hp, hp2, hpd⟩ := upperExponent_spec (d := d) hα2 hαd
  have hp1 : 1 < upperExponent d α := by linarith
  have hb0 : ∀ k, b k ≤ b 0 := antitone_le_zero hanti
  have hmeas : ∀ k, AEStronglyMeasurable (seqSolReal N α β b q k) P := fun k =>
    (measurable_seqSol N α β b q k).ennreal_toReal.aestronglyMeasurable
  refine ⟨unifIntegrable_of_approx fun ε hε => ?_,
    iSup_eLpNorm_seqSolReal_lt_top hM hα hβ hb hq⟩
  obtain ⟨B, hB0, hBε⟩ : ∃ B : ℝ, b 0 ≤ B
      ∧ ENNReal.ofReal (2 * α * β * q.1 / (α - 1) * B ^ (1 - α)) ≤ ε := by
    by_cases hεt : ε = ∞
    · exact ⟨b 0, le_rfl, hεt ▸ le_top⟩
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    have ht : Tendsto (fun B : ℝ => 2 * α * β * q.1 / (α - 1) * B ^ (1 - α)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := α - 1) (by linarith)).const_mul
        (2 * α * β * q.1 / (α - 1))
      simp only [neg_sub, mul_zero] at h
      exact h
    obtain ⟨B, hB1, hB2⟩ :=
      ((ht.eventually (gt_mem_nhds he)).and (eventually_ge_atTop (b 0))).exists
    exact ⟨B, hB2, ENNReal.ofReal_le_of_le_toReal hB1.le⟩
  have hmT : ∀ k, Measurable fun ω : Ω => cutoffSol α β (b k) B (N ω) q := fun k => by
    have h := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := b k) (b := B)).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  refine ⟨fun k ω => (cutoffSol α β (b k) B (N ω) q).toReal, ?_, fun k => ?_⟩
  · exact (uniformIntegrable_toReal_of_lintegral_rpow_le hmT hp1 ENNReal.ofReal_ne_top
      (fun k => lintegral_cutoffSol_rpow_le hM hα hβ (hb k) ((hb0 k).trans hB0) hp hp2 hpd hq
        q.2)).unifIntegrable
  · rw [eLpNorm_one_eq_lintegral_eNorm
      ((hmeas k).sub (hmT k).ennreal_toReal.aestronglyMeasurable)]
    refine (lintegral_mono fun ω => ?_).trans
      ((lintegral_cutoffSolTop_sub_le' hM hα hβ (hb k) ((hb0 k).trans hB0) hq q.2).trans hBε)
    exact enorm_toReal_sub_toReal_le _ _

/-! ### The limit along the cut-off levels -/

variable (N α β b q) in
/-- The limit of `u_{(b_k,∞)}(t,x)` as `k → ∞`. -/
noncomputable def seqLimit (P : Measure Ω) : Ω → ℝ :=
  (seqFiltration N α β b q).limitProcess (seqSolReal N α β b q) P

/-- Almost sure convergence along the cut-off levels. -/
theorem ae_tendsto_seqLimit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, Tendsto (fun k => seqSolReal N α β b q k ω) atTop (𝓝 (seqLimit N α β b q P ω)) :=
  (martingale_seqSol hM hα hβ hb hanti hq).submartingale.ae_tendsto_limitProcess
    (iSup_eLpNorm_seqSolReal_lt_top hM hα hβ hb hq)

theorem seqLimit_nonneg (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, 0 ≤ seqLimit N α β b q P ω := by
  filter_upwards [ae_tendsto_seqLimit hM hα hβ hb hanti hq] with ω hω
  exact ge_of_tendsto' hω fun k => ENNReal.toReal_nonneg

theorem integrable_seqLimit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    Integrable (seqLimit N α β b q P) P :=
  memLp_one_iff_integrable.mp (Filtration.memLp_limitProcess_of_eLpNorm_bdd
    (fun k => ((martingale_seqSol hM hα hβ hb hanti hq).integrable k).aestronglyMeasurable)
    (iSup_eLpNorm_seqSolReal_lt_top hM hα hβ hb hq))

/-- Convergence in `L¹` along the cut-off levels. -/
theorem tendsto_eLpNorm_seqLimit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k)
    (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    Tendsto (fun k => eLpNorm (seqSolReal N α β b q k - seqLimit N α β b q P) 1 P) atTop
      (𝓝 0) :=
  (martingale_seqSol hM hα hβ hb hanti hq).submartingale.tendsto_eLpNorm_one_limitProcess
    (uniformIntegrable_seqSolReal hM hα hα2 hαd hβ hb hanti hq)

lemma tendsto_lintegral_enorm_seqLimit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k)
    (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    Tendsto (fun k => ∫⁻ ω, ‖seqSolReal N α β b q k ω - seqLimit N α β b q P ω‖ₑ ∂P) atTop
      (𝓝 0) := by
  have hL1 := tendsto_eLpNorm_seqLimit hM hα hα2 hαd hβ hb hanti hq
  have e : ∀ k, eLpNorm (seqSolReal N α β b q k - seqLimit N α β b q P) 1 P
      = ∫⁻ ω, ‖seqSolReal N α β b q k ω - seqLimit N α β b q P ω‖ₑ ∂P := fun k =>
    eLpNorm_one_eq_lintegral_eNorm
      ((integrable_seqSolReal hM hα hβ hb hq k).aestronglyMeasurable.sub
        (integrable_seqLimit hM hα hβ hb hanti hq).aestronglyMeasurable)
  simp_rw [e] at hL1
  exact hL1

/-- The limit has mean one. -/
theorem integral_seqLimit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k)
    (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    ∫ ω, seqLimit N α β b q P ω ∂P = 1 := by
  have hint := integrable_seqLimit (N := N) (b := b) (q := q) hM hα hβ hb hanti hq
  have hlim := tendsto_integral_of_L1 (seqLimit N α β b q P) hint.aestronglyMeasurable
    (Eventually.of_forall fun k => integrable_seqSolReal hM hα hβ hb hq k)
    (tendsto_lintegral_enorm_seqLimit hM hα hα2 hαd hβ hb hanti hq)
  have hconst : ∀ k, ∫ ω, seqSolReal N α β b q k ω ∂P = 1 := by
    intro k
    have h := integral_toReal (measurable_seqSol N α β b q k).aemeasurable
      (ae_seqSol_lt_top hM hα hβ hb hq k)
    rw [lintegral_seqSol hM hα hβ hb hq k] at h
    simpa [seqSolReal] using h
  simp_rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Theorem 2.4 along cut-off levels, for a general noise.**  For `1 < α < 2`,
`d (α - 1) / 2 < 1`, `β ≥ 0`, `t ≥ 0` and levels `b 0 ≥ b 1 ≥ … > 0`: `u_{(b_k,∞)}(t,x)`
converges almost surely and in `L¹`; the limit is nonnegative and has mean one. -/
theorem tendsto_seqSol (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (hb : ∀ k, 0 < b k)
    (hanti : ∀ k, b (k + 1) ≤ b k) (hq : 0 ≤ q.1) :
    (∀ᵐ ω ∂P, Tendsto (fun k => seqSolReal N α β b q k ω) atTop (𝓝 (seqLimit N α β b q P ω)))
      ∧ Tendsto (fun k => eLpNorm (seqSolReal N α β b q k - seqLimit N α β b q P) 1 P) atTop
          (𝓝 0)
      ∧ (∀ᵐ ω ∂P, 0 ≤ seqLimit N α β b q P ω)
      ∧ ∫ ω, seqLimit N α β b q P ω ∂P = 1 :=
  ⟨ae_tendsto_seqLimit hM hα hβ hb hanti hq,
    tendsto_eLpNorm_seqLimit hM hα hα2 hαd hβ hb hanti hq,
    seqLimit_nonneg hM hα hβ hb hanti hq, integral_seqLimit hM hα hα2 hαd hβ hb hanti hq⟩

/-! ### The limit `a ↓ 0` over all real `a` -/

omit [IsProbabilityMeasure P] in
/-- If `g ≥ 0` on `s`, `g ≤ 0` off `s`, and `g`, `f` have the same integrals over `s` and over
its complement, then `∫ |g| ≤ ∫ |f|`. -/
lemma integral_abs_le_of_setIntegral_eq {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : Integrable g P) {s : Set Ω} (hs : MeasurableSet s) (hpos : ∀ ω ∈ s, 0 ≤ g ω)
    (hneg : ∀ ω ∈ sᶜ, g ω ≤ 0) (h1 : ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P)
    (h2 : ∫ ω in sᶜ, g ω ∂P = ∫ ω in sᶜ, f ω ∂P) :
    ∫ ω, |g ω| ∂P ≤ ∫ ω, |f ω| ∂P := by
  have e1 : ∫ ω in s, |g ω| ∂P = ∫ ω in s, g ω ∂P :=
    setIntegral_congr_fun hs fun ω hω => abs_of_nonneg (hpos ω hω)
  have e2 : ∫ ω in sᶜ, |g ω| ∂P = -∫ ω in sᶜ, g ω ∂P := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hs.compl fun ω hω => abs_of_nonpos (hneg ω hω)
  have a1 : ∫ ω in s, f ω ∂P ≤ ∫ ω in s, |f ω| ∂P :=
    integral_mono hf.integrableOn hf.abs.integrableOn fun ω => le_abs_self _
  have a2 : -∫ ω in sᶜ, f ω ∂P ≤ ∫ ω in sᶜ, |f ω| ∂P := by
    rw [← integral_neg]
    exact integral_mono hf.neg.integrableOn hf.abs.integrableOn fun ω => neg_le_abs _
  rw [← integral_add_compl hs hg.abs, ← integral_add_compl hs hf.abs, e1, e2, h1, h2]
  linarith

omit [IsProbabilityMeasure P] in
lemma eLpNorm_one_eq_ofReal_integral_abs {h : Ω → ℝ} (hh : Integrable h P) :
    eLpNorm h 1 P = ENNReal.ofReal (∫ ω, |h ω| ∂P) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh]
  rfl

/-- For an event `{N ∈ S}` that does not change when an atom with mark `≤ a` is added,
`E[u_{(a,∞)}(t,x); N ∈ S] = E[u(t,x); N ∈ S]`, where `u(t,x)` is the limit along `b`. -/
lemma setIntegral_cutoffSolTop_eq_seqLimit (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β)
    (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hb0 : Tendsto b atTop (𝓝 0))
    (hq : 0 ≤ q.1) {a : ℝ} (ha : 0 < a) (S : Set (Measure (Atom (Fin d → ℝ))))
    (hS : MeasurableSet {ω | N ω ∈ S})
    (hinv : ∀ ω p, p.2.2 ≤ a → (N ω + Measure.dirac p ∈ S ↔ N ω ∈ S)) :
    ∫ ω in {ω | N ω ∈ S}, (cutoffSolTop α β a (N ω) q).toReal ∂P
      = ∫ ω in {ω | N ω ∈ S}, seqLimit N α β b q P ω ∂P := by
  have hint := integrable_seqLimit (N := N) (b := b) (q := q) hM hα hβ hb hanti hq
  have hF : Tendsto (fun k => ∫⁻ ω, ‖seqSolReal N α β b q k ω - seqLimit N α β b q P ω‖ₑ
      ∂(P.restrict {ω | N ω ∈ S})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_lintegral_enorm_seqLimit hM hα hα2 hαd hβ hb hanti hq) (fun _ => zero_le)
      (fun k => lintegral_mono' Measure.restrict_le_self le_rfl)
  have hlim := tendsto_integral_of_L1 (μ := P.restrict {ω | N ω ∈ S}) (seqLimit N α β b q P)
    hint.aestronglyMeasurable.restrict
    (Eventually.of_forall fun k => (integrable_seqSolReal hM hα hβ hb hq k).restrict) hF
  have hlt : ∫⁻ ω, cutoffSolTop α β a (N ω) q ∂P ≠ ∞ := by
    rw [lintegral_cutoffSolTop hM hα hβ ha hq q.2]
    exact ENNReal.one_ne_top
  have hev : ∀ᶠ k in atTop, ∫ ω in {ω | N ω ∈ S}, seqSolReal N α β b q k ω ∂P
      = ∫ ω in {ω | N ω ∈ S}, (cutoffSolTop α β a (N ω) q).toReal ∂P := by
    filter_upwards [hb0.eventually (Iic_mem_nhds ha)] with k hk
    have h1 : ∫ ω in {ω | N ω ∈ S}, seqSolReal N α β b q k ω ∂P
        = (∫⁻ ω in {ω | N ω ∈ S}, seqSol N α β b q k ω ∂P).toReal :=
      integral_toReal (measurable_seqSol N α β b q k).aemeasurable
        (ae_restrict_of_ae (ae_seqSol_lt_top hM hα hβ hb hq k))
    have h2 : ∫ ω in {ω | N ω ∈ S}, (cutoffSolTop α β a (N ω) q).toReal ∂P
        = (∫⁻ ω in {ω | N ω ∈ S}, cutoffSolTop α β a (N ω) q ∂P).toReal :=
      integral_toReal (measurable_cutoffSolTop_at α β a q).aemeasurable
        (ae_restrict_of_ae (ae_lt_top (measurable_cutoffSolTop_at α β a q) hlt))
    rw [h1, h2]
    congr 1
    exact setLIntegral_cutoffSolTop_eq hM hα hβ (hb k) hk S hS hinv q hq
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)) hlim

/-- For `0 < a ≤ b j`: `E|u_{(a,∞)}(t,x) - u(t,x)| ≤ 2 E|u_{(b_j,∞)}(t,x) - u(t,x)|`. -/
theorem eLpNorm_cutoffSolTop_sub_seqLimit_le (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β)
    (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hb0 : Tendsto b atTop (𝓝 0))
    (hq : 0 ≤ q.1) {a : ℝ} (ha : 0 < a) {j : ℕ} (haj : a ≤ b j) :
    eLpNorm (fun ω => (cutoffSolTop α β a (N ω) q).toReal - seqLimit N α β b q P ω) 1 P
      ≤ 2 * eLpNorm (seqSolReal N α β b q j - seqLimit N α β b q P) 1 P := by
  have hu := integrable_seqLimit (N := N) (b := b) (q := q) hM hα hβ hb hanti hq
  have hUj := integrable_seqSolReal (N := N) (b := b) (q := q) hM hα hβ hb hq j
  have hlt : ∫⁻ ω, cutoffSolTop α β a (N ω) q ∂P ≠ ∞ := by
    rw [lintegral_cutoffSolTop hM hα hβ ha hq q.2]
    exact ENNReal.one_ne_top
  have hUa : Integrable (fun ω => (cutoffSolTop α β a (N ω) q).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (measurable_cutoffSolTop_at α β a q).aemeasurable hlt
  -- the event `u_{(a,∞)} ≤ u_{(b_j,∞)}`
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Measure (Atom (Fin d → ℝ))), S = {n |
      (cutoffSolTop α β a n q).toReal ≤ (cutoffSolTop α β (b j) n q).toReal} := ⟨_, rfl⟩
  have hS : MeasurableSet {ω | N ω ∈ S} := by
    rw [hSdef]
    exact measurableSet_le (measurable_cutoffSolTop_at α β a q).ennreal_toReal
      (measurable_cutoffSolTop_at α β (b j) q).ennreal_toReal
  have hinv : ∀ ω p, p.2.2 ≤ a → (N ω + Measure.dirac p ∈ S ↔ N ω ∈ S) := by
    intro ω p hp
    rw [hSdef]
    simp only [mem_ofPred_eq]
    rw [cutoffSolTop_add_dirac α β (N ω) hp q,
      cutoffSolTop_add_dirac α β (N ω) (hp.trans haj) q]
  have hinv' : ∀ ω p, p.2.2 ≤ a → (N ω + Measure.dirac p ∈ Sᶜ ↔ N ω ∈ Sᶜ) :=
    fun ω p hp => not_congr (hinv ω p hp)
  have hI := setIntegral_cutoffSolTop_eq_seqLimit hM hα hα2 hαd hβ hb hanti hb0 hq ha S hS hinv
  have hI' : ∫ ω in {ω | N ω ∈ S}ᶜ, (cutoffSolTop α β a (N ω) q).toReal ∂P
      = ∫ ω in {ω | N ω ∈ S}ᶜ, seqLimit N α β b q P ω ∂P :=
    setIntegral_cutoffSolTop_eq_seqLimit hM hα hα2 hαd hβ hb hanti hb0 hq ha Sᶜ hS.compl hinv'
  -- `g = u_{(b_j,∞)} - u_{(a,∞)}` and `f = u_{(b_j,∞)} - u`
  have hg : Integrable (fun ω => seqSolReal N α β b q j ω
      - (cutoffSolTop α β a (N ω) q).toReal) P := hUj.sub hUa
  have hf : Integrable (fun ω => seqSolReal N α β b q j ω - seqLimit N α β b q P ω) P :=
    hUj.sub hu
  have h1 : ∫ ω in {ω | N ω ∈ S}, (seqSolReal N α β b q j ω
        - (cutoffSolTop α β a (N ω) q).toReal) ∂P
      = ∫ ω in {ω | N ω ∈ S}, (seqSolReal N α β b q j ω - seqLimit N α β b q P ω) ∂P := by
    rw [integral_sub hUj.integrableOn hUa.integrableOn,
      integral_sub hUj.integrableOn hu.integrableOn, hI]
  have h2 : ∫ ω in {ω | N ω ∈ S}ᶜ, (seqSolReal N α β b q j ω
        - (cutoffSolTop α β a (N ω) q).toReal) ∂P
      = ∫ ω in {ω | N ω ∈ S}ᶜ, (seqSolReal N α β b q j ω - seqLimit N α β b q P ω) ∂P := by
    rw [integral_sub hUj.integrableOn hUa.integrableOn,
      integral_sub hUj.integrableOn hu.integrableOn, hI']
  have hpos : ∀ ω ∈ {ω | N ω ∈ S}, 0 ≤ seqSolReal N α β b q j ω
      - (cutoffSolTop α β a (N ω) q).toReal := by
    intro ω hω
    have hω' : N ω ∈ S := hω
    rw [hSdef] at hω'
    exact sub_nonneg.mpr hω'
  have hneg : ∀ ω ∈ {ω | N ω ∈ S}ᶜ, seqSolReal N α β b q j ω
      - (cutoffSolTop α β a (N ω) q).toReal ≤ 0 := by
    intro ω hω
    have hω' : ¬ N ω ∈ S := hω
    rw [hSdef] at hω'
    exact sub_nonpos.mpr (le_of_not_ge hω')
  have habs := integral_abs_le_of_setIntegral_eq hf hg hS hpos hneg h1 h2
  have hgf : eLpNorm (fun ω => seqSolReal N α β b q j ω
        - (cutoffSolTop α β a (N ω) q).toReal) 1 P
      ≤ eLpNorm (fun ω => seqSolReal N α β b q j ω - seqLimit N α β b q P ω) 1 P := by
    rw [eLpNorm_one_eq_ofReal_integral_abs hg, eLpNorm_one_eq_ofReal_integral_abs hf]
    exact ENNReal.ofReal_le_ofReal habs
  have e1 : (fun ω => (cutoffSolTop α β a (N ω) q).toReal - seqLimit N α β b q P ω)
      = (fun ω => (cutoffSolTop α β a (N ω) q).toReal - seqSolReal N α β b q j ω)
        + fun ω => seqSolReal N α β b q j ω - seqLimit N α β b q P ω := by
    funext ω
    simp only [Pi.add_apply]
    ring
  have e2 : eLpNorm (fun ω => (cutoffSolTop α β a (N ω) q).toReal - seqSolReal N α β b q j ω)
        1 P
      = eLpNorm (fun ω => seqSolReal N α β b q j ω - (cutoffSolTop α β a (N ω) q).toReal)
        1 P :=
    eLpNorm_sub_comm (fun ω => (cutoffSolTop α β a (N ω) q).toReal)
      (seqSolReal N α β b q j) 1 P
  have e3 : (seqSolReal N α β b q j - seqLimit N α β b q P)
      = fun ω => seqSolReal N α β b q j ω - seqLimit N α β b q P ω := rfl
  rw [e1, e3, two_mul]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add (e2.le.trans hgf) le_rfl)

end Sequence

/-! ### Theorem 2.4 -/

/-- The cut-off levels `1 / (k + 1)`. -/
noncomputable def invLevel (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma invLevel_pos (k : ℕ) : 0 < invLevel k := by
  unfold invLevel
  positivity

lemma invLevel_anti (k : ℕ) : invLevel (k + 1) ≤ invLevel k := by
  unfold invLevel
  have h : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  exact one_div_le_one_div_of_le h (by linarith)

lemma tendsto_invLevel : Tendsto invLevel atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable (N α β) in
/-- The solution `u(t,x)`: the limit of the cut-off solutions `u_{(a,∞)}(t,x)` as `a ↓ 0`. -/
noncomputable def solLimit (P : Measure Ω) (q : ℝ × (Fin d → ℝ)) : Ω → ℝ :=
  seqLimit N α β invLevel q P

/-- **Theorem 2.4, convergence of the cut-off solutions.**  Let `N` satisfy the Mecke equation
with intensity `dr dy ν_α(dz)` under `P`, `1 < α < 2`, `d (α - 1) / 2 < 1` (that is,
`α < min(2, 1 + 2/d)`), `β ≥ 0`, `t ≥ 0`.  Then `u_{(a,∞)}(t,x) → u(t,x)` in `L¹(P)` as `a ↓ 0`;
`u(t,x)` is integrable, nonnegative, and `E[u(t,x)] = 1`. -/
theorem tendsto_cutoffSolTop (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    Tendsto (fun a => eLpNorm
        (fun ω => (cutoffSolTop α β a (N ω) q).toReal - solLimit N α β P q ω) 1 P)
        (𝓝[>] 0) (𝓝 0)
      ∧ Integrable (solLimit N α β P q) P
      ∧ (∀ᵐ ω ∂P, 0 ≤ solLimit N α β P q ω)
      ∧ ∫ ω, solLimit N α β P q ω ∂P = 1 := by
  refine ⟨?_, integrable_seqLimit hM hα hβ invLevel_pos invLevel_anti hq,
    seqLimit_nonneg hM hα hβ invLevel_pos invLevel_anti hq,
    integral_seqLimit hM hα hα2 hαd hβ invLevel_pos invLevel_anti hq⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hL1 := tendsto_eLpNorm_seqLimit (N := N) (b := invLevel) (q := q) hM hα hα2 hαd hβ
    invLevel_pos invLevel_anti hq
  have h2 : Tendsto (fun k => 2 * eLpNorm (seqSolReal N α β invLevel q k
      - seqLimit N α β invLevel q P) 1 P) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hL1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    rw [mul_zero] at h
    exact h
  obtain ⟨j, hj⟩ := ((ENNReal.tendsto_nhds_zero.mp h2) ε hε).exists
  filter_upwards [Ioc_mem_nhdsGT (invLevel_pos j)] with a ha
  exact (eLpNorm_cutoffSolTop_sub_seqLimit_le hM hα hα2 hαd hβ invLevel_pos invLevel_anti
    tendsto_invLevel hq ha.1 ha.2).trans hj

/-- **The limit does not depend on the cut-off levels.**  For levels `b 0 ≥ b 1 ≥ … > 0` with
`b k → 0`, the almost sure limit of `u_{(b_k,∞)}(t,x)` is `u(t,x)`, almost surely. -/
theorem seqLimit_ae_eq_solLimit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {b : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hanti : ∀ k, b (k + 1) ≤ b k) (hb0 : Tendsto b atTop (𝓝 0))
    {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1) :
    seqLimit N α β b q P =ᵐ[P] solLimit N α β P q := by
  have hmain := tendsto_cutoffSolTop (N := N) (P := P) hM hα hα2 hαd hβ q hq
  have hb' : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb0, Eventually.of_forall hb⟩
  have h1 : Tendsto (fun k => eLpNorm
      (fun ω => (cutoffSolTop α β (b k) (N ω) q).toReal - solLimit N α β P q ω) 1 P) atTop
      (𝓝 0) := hmain.1.comp hb'
  have h2 := tendsto_eLpNorm_seqLimit (N := N) (b := b) (q := q) hM hα hα2 hαd hβ hb hanti hq
  have hle : ∀ k, eLpNorm (seqLimit N α β b q P - solLimit N α β P q) 1 P
      ≤ eLpNorm (seqSolReal N α β b q k - seqLimit N α β b q P) 1 P
        + eLpNorm (fun ω => (cutoffSolTop α β (b k) (N ω) q).toReal - solLimit N α β P q ω)
          1 P := by
    intro k
    have e : seqLimit N α β b q P - solLimit N α β P q
        = (seqLimit N α β b q P - seqSolReal N α β b q k)
          + fun ω => (cutoffSolTop α β (b k) (N ω) q).toReal - solLimit N α β P q ω := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply, seqSolReal, seqSol]
      ring
    rw [e]
    exact (eLpNorm_add_le le_rfl).trans
      (add_le_add (le_of_eq (eLpNorm_sub_comm (seqLimit N α β b q P) (seqSolReal N α β b q k)
        1 P)) le_rfl)
  have hsum := h2.add h1
  rw [add_zero] at hsum
  have hzero : eLpNorm (seqLimit N α β b q P - solLimit N α β P q) 1 P = 0 :=
    le_antisymm (ge_of_tendsto' hsum hle) zero_le
  have hae := (eLpNorm_eq_zero_iff one_ne_zero).mp hzero
  filter_upwards [hae] with ω hω
  have h' : seqLimit N α β b q P ω - solLimit N α β P q ω = 0 := hω
  exact sub_eq_zero.mp h'

/-- **Existence.**  For `1 < α < 2`, `d (α - 1) / 2 < 1`, `β ≥ 0`: there are a probability
space, a noise `N` with intensity `dr dy ν_α(dz)`, and for every `(t,x)` with `t ≥ 0` a random
variable `u(t,x) ≥ 0` with `E[u(t,x)] = 1` such that `u_{(a,∞)}(t,x) → u(t,x)` in `L¹` as
`a ↓ 0`. -/
theorem exists_solution (d : ℕ) {α β : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin d → ℝ)))
      (u : ℝ × (Fin d → ℝ) → Ω → ℝ),
      IsProbabilityMeasure P ∧ SatisfiesMecke N P (intensity d α) ∧
      ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 →
        Tendsto (fun a => eLpNorm (fun ω => (cutoffSolTop α β a (N ω) q).toReal - u q ω) 1 P)
            (𝓝[>] 0) (𝓝 0)
          ∧ Integrable (u q) P ∧ (∀ᵐ ω ∂P, 0 ≤ u q ω) ∧ ∫ ω, u q ω ∂P = 1 := by
  obtain ⟨Ω, mΩ, P, N, hP, hN, hM⟩ := exists_poisson d α
  exact ⟨Ω, mΩ, P, N, fun q => solLimit N α β P q, hP, hM, fun q hq =>
    tendsto_cutoffSolTop hM hα hα2 hαd hβ q hq⟩

end StablePAM

#print axioms StablePAM.setLIntegral_cutoffSolTop_eq
#print axioms StablePAM.martingale_seqSol
#print axioms StablePAM.uniformIntegrable_seqSolReal
#print axioms StablePAM.tendsto_seqSol
#print axioms StablePAM.eLpNorm_cutoffSolTop_sub_seqLimit_le
#print axioms StablePAM.tendsto_cutoffSolTop
#print axioms StablePAM.seqLimit_ae_eq_solLimit
#print axioms StablePAM.exists_solution
