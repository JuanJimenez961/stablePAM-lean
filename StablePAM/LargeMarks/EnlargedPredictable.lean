import StablePAM.LargeMarks.CompensatedMarkExpansion
import StablePAM.Solution.PredictableUniqueness

/-! Joint predictability of the integrands in the large-mark expansion when
the entire small configuration is revealed at time zero. -/
open MeasureTheory ProbabilityTheory ENNReal Set
open scoped NNReal
namespace StablePAM
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

noncomputable def revealedFiltration (M N : Kernel Ω (Atom X)) : Filtration ℝ≥0 (‹MeasurableSpace Ω›) :=
  positiveNoiseFiltration N ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap (fun ω => M ω) inferInstance) M.measurable.comap_le

private lemma predictable_mono {F G : Filtration ℝ≥0 (‹MeasurableSpace Ω›)} (h : F ≤ G) :
    F.predictable ≤ G.predictable := by
  apply MeasurableSpace.generateFrom_le
  intro U hU
  rcases hU with ⟨A,hA,rfl⟩ | ⟨i,A,hA,rfl⟩
  · exact measurableSet_predictable_singleton_bot_prod (h _ _ hA)
  · exact measurableSet_predictable_Ioi_prod (h _ _ hA)

private lemma predictable_time (F : Filtration ℝ≥0 (‹MeasurableSpace Ω›)) :
    Measurable[F.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  apply measurable_of_Ioi
  intro b
  rw [show (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi b = Ioi b ×ˢ univ by ext z; simp]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

private lemma measurable_revealed (M N : Kernel Ω (Atom X)) :
    Measurable[(revealedFiltration M N).predictable] (fun v : ℝ≥0 × Ω => M v.2) := by
  intro B hB
  have h0 : MeasurableSet[(revealedFiltration M N) 0] ((fun ω => M ω) ⁻¹' B) := by
    exact (show Filtration.const ℝ≥0 _ M.measurable.comap_le ≤ revealedFiltration M N from le_sup_right)
      0 _ ⟨B,hB,rfl⟩
  have h := (measurableSet_predictable_singleton_bot_prod h0).union (measurableSet_predictable_Ioi_prod h0)
  apply h.congr
  ext v
  rcases eq_or_lt_of_le (show 0 ≤ v.1 from zero_le) with he | he
  · simp [he.symm]
  · simp [he.ne',he]


def posTime : Set (Atom X) := {z | 0 < z.1}

lemma measurableSet_posTime : MeasurableSet (posTime (X := X)) :=
  (measurableSet_Ioi (a := (0 : ℝ))).preimage (measurable_fst : Measurable (Prod.fst : Atom X → ℝ))

private lemma lintegral_link_pos (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    {l : ℝ} (hl : 0 ≤ l) (v : ℝ × X) (f : ℝ × X → ℝ≥0∞) (m : Measure (Atom X)) :
    (∫⁻ z, link ρ w l v z * f (z.1,z.2.1) ∂m.restrict posTime) =
      ∫⁻ z, link ρ w l v z * f (z.1,z.2.1) ∂m := by
  rw [← lintegral_indicator measurableSet_posTime]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ posTime
  · rw [indicator_of_mem hz]
  · simp [indicator_of_notMem hz,link,show ¬(l < z.1 ∧ z.1 < v.1) from fun h => hz (hl.trans_lt h.1)]

private lemma solK_posTime (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (c : ℝ) (m : Measure (Atom X)) (v q : ℝ × X) (hv : 0 ≤ v.1) :
    solK ρ w c (m.restrict posTime) v q = solK ρ w c m v q := by
  have e (n : ℕ) : ∀ u, chain ρ w v.1 (kprof ρ v.1 v.2) (m.restrict posTime) n u =
      chain ρ w v.1 (kprof ρ v.1 v.2) m n u := by
    induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; simp only [chain,ih]; exact lintegral_link_pos ρ w hv u _ m
  unfold solK sol
  simp only [e]

private lemma chain₂_strictPast (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (g : ℝ × X → ℝ≥0∞) (m n : Measure (Atom X)) (t : ℝ≥0) (i j : ℕ) (q : ℝ × X) (hq : q.1 ≤ t) :
    chain₂ ρ w 0 g (m.restrict posTime) (strictPast t n) i j q = chain₂ ρ w 0 g m n i j q := by
  have hS : MeasurableSet {z : Atom X | 0 < z.1 ∧ z.1 < t} := measurableSet_Ioo.preimage measurable_fst
  have step (f F : ℝ × X → ℝ≥0∞) (he : ∀ v : ℝ × X, v.1 ≤ t → f v = F v)
      (v : ℝ × X) (hv : v.1 ≤ t) :
      (∫⁻ z, link ρ w 0 v z * f (z.1,z.2.1) ∂m.restrict posTime) = (∫⁻ z, link ρ w 0 v z * F (z.1,z.2.1) ∂m) ∧
      (∫⁻ z, link ρ w 0 v z * f (z.1,z.2.1) ∂strictPast t n) = ∫⁻ z, link ρ w 0 v z * F (z.1,z.2.1) ∂n := by
    have ep (z : Atom X) : link ρ w 0 v z * f (z.1,z.2.1) = link ρ w 0 v z * F (z.1,z.2.1) := by
      by_cases hz : 0 < z.1 ∧ z.1 < v.1
      · rw [he (z.1,z.2.1) (hz.2.le.trans hv)]
      · simp [link,hz]
    refine ⟨(lintegral_link_pos ρ w le_rfl v f m).trans (lintegral_congr ep),?_⟩
    simp only [strictPast,← lintegral_indicator hS]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ {z : Atom X | 0 < z.1 ∧ z.1 < t}
    · rw [indicator_of_mem hz,ep]
    · simp [indicator_of_notMem hz,link,show ¬(0 < z.1 ∧ z.1 < v.1) from fun h => hz ⟨h.1,h.2.trans_le hv⟩]
  refine nat_two_induction (motive := fun i j => ∀ v : ℝ × X, v.1 ≤ t →
    chain₂ ρ w 0 g (m.restrict posTime) (strictPast t n) i j v = chain₂ ρ w 0 g m n i j v) ?_ ?_ ?_ ?_ i j q hq
  · simp only [chain₂_zero_zero,implies_true]
  · intro i ih v hv; simp only [chain₂_succ_zero]; exact (step _ _ ih v hv).1
  · intro j ih v hv; simp only [chain₂_zero_succ]; exact (step _ _ ih v hv).2
  · intro i j hi hj v hv; simp only [chain₂_succ_succ]; exact congrArg₂ (·+·) (step _ _ hi v hv).1 (step _ _ hj v hv).2

attribute [local irreducible] solK sol largePositiveTerm

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α : ℝ}

/-- A version jointly predictable in time and sample and Borel in space and
mark. The exceptional set is independent of the integration point. -/
theorem exists_predictable_large_integrand (hN : SatisfiesMecke N P (intensity d α))
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (β cs cl : ℝ)
    (k : ℕ) (q : ℝ × (Fin d → ℝ)) :
    let M := N.restrict (measurableSet_markSet (X := Fin d → ℝ) hI)
    let Mpos := M.restrict measurableSet_posTime
    let L := N.restrict (measurableSet_markSet (X := Fin d → ℝ) hJ)
    ∃ f : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) → ℝ,
      Measurable[(revealedFiltration Mpos L).predictable.prod inferInstance] f ∧
      ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (x : Fin d → ℝ) z,
        f ((t,ω),x,z) = (mediumWeight (solK heat (weightAll β) cs (M ω)) (weightAll β) q ((t:ℝ),x,z)).toReal *
          signedLargeTerm heat (weightAll β) (fun _ => 1) cs (M ω) (L ω) cl k (t,x) := by
  classical
  let M := N.restrict (measurableSet_markSet (X := Fin d → ℝ) hI)
  let Mpos := M.restrict measurableSet_posTime
  let L := N.restrict (measurableSet_markSet (X := Fin d → ℝ) hJ)
  let μ := (intensity d α).restrict (markSet I)
  let ν := (intensity d α).restrict (markSet J)
  have hsmallFinite (i : ℕ) := ae_count_lt_top (satisfiesMecke_restrict hN (measurableSet_markSet hI)) (measurableSet_finPart μ i) (measure_finPart_ne_top μ i)
  -- large and small measures can be replaced by finite-piece kernels on one common event.
  have heM := ae_all_iff.mpr hsmallFinite
  have hfin : ∀ᵐ ω ∂P, ∀ i, L ω (finPart ν i) < ∞ := ae_all_iff.mpr fun i =>
    ae_count_lt_top (satisfiesMecke_restrict hN (measurableSet_markSet hJ)) (measurableSet_finPart _ _) (measure_finPart_ne_top _ _)
  let : MeasurableSpace (ℝ≥0 × Ω) := (revealedFiltration Mpos L).predictable
  have hlarge : Measurable (fun v : ℝ≥0 × Ω => strictPast v.1 (L v.2)) :=
    (measurable_strictPast L).mono (predictable_mono (show positiveNoiseFiltration L ≤ revealedFiltration Mpos L from le_sup_left)) le_rfl
  let S := (finitize μ).comap (fun v : ℝ≥0 × Ω => Mpos v.2) (measurable_revealed Mpos L)
  let B := (finitize ν).comap (fun v : ℝ≥0 × Ω => strictPast v.1 (L v.2)) hlarge
  let tx := fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => ((v.1.1:ℝ),v.2.1)
  let pt := fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => ((v.1.1:ℝ),v.2.1,v.2.2)
  have ht := NNReal.continuous_coe.measurable.comp (predictable_time (revealedFiltration Mpos L))
  have htx : Measurable tx := (ht.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hpt : Measurable pt := (ht.comp measurable_fst).prodMk measurable_snd
  let Z := fun (v : ℝ≥0 × Ω) => solK heat (weightAll β) cs (S v)
  have hZ : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => Z v.1 (tx v) q :=
    by
      have hm : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => ((tx v,q),v.1) :=
        (htx.prodMk measurable_const).prodMk measurable_fst
      have h := (measurable_solK_kernel heat (weightAll β) measurable_heat (measurable_weightAll β) cs S).comp hm
      exact h
  have hw := measurable_weightAll β
  have hK : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => mediumWeight (Z v.1) (weightAll β) q (pt v) := by
    have htest : MeasurableSet {v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) | 0 < (pt v).1 ∧ (pt v).1 < q.1} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst.comp hpt)).inter
        (measurableSet_lt (measurable_fst.comp hpt) (measurable_const (a := q.1)))
    have hmark : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => weightAll β v.2.2 :=
      hw.comp (measurable_snd.comp measurable_snd)
    unfold mediumWeight
    exact Measurable.ite htest (hmark.mul hZ) (measurable_const (a := (0:ℝ≥0∞)))
  have hU (j) : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) =>
      largePositiveTerm heat (weightAll β) 0 (fun _ => 1) cs (S v.1) (B v.1) j (tx v) := by
    have hE : Measurable fun v => ENNReal.ofReal (Real.exp (-(cs*((tx v).1-0)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((measurable_fst.comp htx).sub measurable_const)).neg))
    unfold largePositiveTerm
    have hpair : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => (tx v,v.1) :=
      htx.prodMk measurable_fst
    have hchains (i : ℕ) := (measurable_chain₂_two_kernels heat (weightAll β) 0 (fun _ => 1)
      measurable_heat hw measurable_const S B i j).comp hpair
    exact hE.mul (Measurable.tsum (L := .unconditional ℕ) hchains)
  let f := fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) => (mediumWeight (Z v.1) (weightAll β) q (pt v)).toReal *
    signedLargeTerm heat (weightAll β) (fun _ => 1) cs (S v.1) (B v.1) cl k (tx v)
  have hSigned : Measurable fun v : (ℝ≥0 × Ω) × ((Fin d → ℝ) × ℝ) =>
      signedLargeTerm heat (weightAll β) (fun _ => 1) cs (S v.1) (B v.1) cl k (tx v) := by
    unfold signedLargeTerm
    apply Finset.measurable_sum
    intro ij _
    exact measurable_const.mul ((((measurable_timeFactor _).comp (measurable_fst.comp htx)).mul (hU _)).ennreal_toReal)
  refine ⟨f,hK.ennreal_toReal.mul hSigned,?_⟩
  filter_upwards [heM,hfin] with ω hM hL
  intro t x z
  have hs : S (t,ω) = (M ω).restrict posTime := finitize_apply_of_ne_top μ (fun i =>
    ne_top_of_le_ne_top (hM i).ne (Measure.restrict_le_self _))
  have hb : B (t,ω) = strictPast t (L ω) := finitize_apply_of_ne_top ν (fun i =>
    ne_top_of_le_ne_top (hL i).ne (Measure.restrict_le_self _))
  dsimp only [f,tx,pt,Z]
  rw [hs,hb]
  have hm : mediumWeight (solK heat (weightAll β) cs ((M ω).restrict posTime)) (weightAll β) q ((t:ℝ),x,z) =
      mediumWeight (solK heat (weightAll β) cs (M ω)) (weightAll β) q ((t:ℝ),x,z) := by
    unfold mediumWeight
    simp only [solK_posTime _ _ _ _ ((t:ℝ),x) q t.2]
  rw [hm]
  apply congrArg (_ * ·)
  unfold signedLargeTerm largePositiveTerm
  apply Finset.sum_congr rfl
  intro ij _
  rw [show (∑' i, chain₂ heat (weightAll β) 0 (fun _ => 1) ((M ω).restrict posTime) (strictPast t (L ω)) i ij.2 ((t:ℝ),x)) =
      ∑' i, chain₂ heat (weightAll β) 0 (fun _ => 1) (M ω) (L ω) i ij.2 ((t:ℝ),x) from
    tsum_congr (fun i => chain₂_strictPast _ _ _ _ _ t i _ _ le_rfl)]
end StablePAM
