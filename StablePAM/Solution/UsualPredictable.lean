import StablePAM.Solution.PredictableCutoff
/-! Cutoff uniqueness after completion and right-continuous augmentation of
the natural filtration. Positive-time predictable fields have raw predictable
versions outside one sample-null set for all times and spatial parameters. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace StablePAM
variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]

/-- Adjoin all ambient measurable null sets, then take right limits. On a
complete ambient probability space this is the usual augmentation. -/
noncomputable def completedAt (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[mΩ] A ∧ ∃ B, MeasurableSet[m] B ∧ ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ,∅,@MeasurableSet.empty Ω m,Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro A ⟨hA,B,hB,he⟩
    exact ⟨hA.compl,Bᶜ,hB.compl,he.mono fun _ h => not_congr h⟩
  measurableSet_iUnion := by
    intro A h
    choose hm B hB he using h
    refine ⟨MeasurableSet.iUnion hm,⋃ i, B i,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [mem_iUnion,hω]

noncomputable def usualAugmentation (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Filtration ℝ≥0 mΩ :=
  let F' : Filtration ℝ≥0 mΩ := ⟨fun i => completedAt P (F i),
    fun i j hij A ⟨hA,B,hB,he⟩ => ⟨hA,B,F.mono hij _ hB,he⟩,fun _ _ h => h.1⟩
  F'.rightCont

lemma exists_raw_at_later {F : Filtration ℝ≥0 mΩ} {P : Measure Ω} {i r : ℝ≥0}
    (hir : i < r) {A : Set Ω} (hA : MeasurableSet[usualAugmentation F P i] A) :
    ∃ B, MeasurableSet[F r] B ∧ ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B := by
  unfold usualAugmentation at hA
  rw [Filtration.rightCont_eq] at hA
  have h : MeasurableSet[completedAt P (F r)] A := (iInf₂_le r hir : (⨅ j > i, completedAt P (F j)) ≤ _) _ hA
  exact h.2

private def positiveVersionSpace {D : Type*} (m : MeasurableSpace D) (P : Measure Ω)
    (eval : ℝ≥0 → Ω → X → D) : MeasurableSpace D where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ ∀ᵐ ω ∂P, ∀ t, 0 < t → ∀ x,
    eval t ω x ∈ A ↔ eval t ω x ∈ B
  measurableSet_empty := ⟨∅,MeasurableSet.empty,Eventually.of_forall fun _ _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B,hB,he⟩
    exact ⟨Bᶜ,hB.compl,he.mono fun _ h t ht x => not_congr (h t ht x)⟩
  measurableSet_iUnion := by
    intro A h
    choose B hB he using h
    refine ⟨⋃ i, B i,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hw
    intro t ht x
    simp only [mem_iUnion,fun i => hw i t ht x]

private lemma predictable_positive_versions (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    (usualAugmentation F P).predictable ≤ positiveVersionSpace F.predictable P
      (fun t ω (_ : Unit) => (t,ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨A,hA,rfl⟩ | ⟨i,A,hA,rfl⟩)
  · refine ⟨∅,@MeasurableSet.empty _ F.predictable,Eventually.of_forall fun ω t ht _ => ?_⟩
    simp [show (⊥ : ℝ≥0) = 0 from rfl,ht.ne']
  · let r := fun j : ℚ => Real.toNNReal (j:ℝ)
    have he (j : ℚ) : ∃ B, MeasurableSet[F (r j)] B ∧ ∀ᵐ ω ∂P, ω ∈ B ↔ i < r j ∧ ω ∈ A := by
      by_cases hij : i < r j
      · obtain ⟨B,hB,e⟩ := exists_raw_at_later hij hA
        exact ⟨B,hB,e.mono fun _ h => by simpa [hij] using h.symm⟩
      · exact ⟨∅,@MeasurableSet.empty _ (F (r j)),Eventually.of_forall fun _ => by simp [hij]⟩
    choose B hB he using he
    refine ⟨⋃ j, Ioi (r j) ×ˢ B j,MeasurableSet.iUnion (fun j => measurableSet_predictable_Ioi_prod (hB j)),?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    intro t ht x
    simp only [mem_iUnion,mem_prod,mem_Ioi,hω]
    constructor
    · rintro ⟨hit,ha⟩
      obtain ⟨j,hj,hj'⟩ := exists_rat_btwn (show (i:ℝ) < t from hit)
      have hh : ((r j : ℝ≥0):ℝ) = j := Real.coe_toNNReal _ (i.2.trans hj.le)
      refine ⟨j,?_,?_,ha⟩
      · change (r j:ℝ) < t
        rwa [hh]
      · change (i:ℝ) < r j
        rwa [hh]
    · rintro ⟨j,hjt,hij,ha⟩
      exact ⟨hij.trans hjt,ha⟩

/-- Recover a jointly raw-predictable version at every positive time outside
a single exceptional set of samples. -/
theorem exists_raw_predictable_version (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    {H : (ℝ≥0 × Ω) × X → ℝ}
    (hH : Measurable[(usualAugmentation F P).predictable.prod inferInstance] H) :
    ∃ K : (ℝ≥0 × Ω) × X → ℝ, Measurable[F.predictable.prod inferInstance] K ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ x, H ((t,ω),x) = K ((t,ω),x) := by
  let m := F.predictable.prod (inferInstance : MeasurableSpace X)
  let m' := positiveVersionSpace m P (fun t ω (x : X) => ((t,ω),x))
  have hle : (usualAugmentation F P).predictable.prod (inferInstance : MeasurableSpace X) ≤ m' := by
    apply sup_le
    · rintro _ ⟨A,hA,rfl⟩
      obtain ⟨B,hB,e⟩ := predictable_positive_versions F P _ hA
      exact ⟨Prod.fst ⁻¹' B,(@measurable_fst _ _ F.predictable inferInstance) hB,
        e.mono fun _ h t ht x => h t ht ()⟩
    · rintro _ ⟨B,hB,rfl⟩
      exact ⟨Prod.snd ⁻¹' B,(@measurable_snd _ _ F.predictable inferInstance) hB,
        Eventually.of_forall fun _ _ _ _ => Iff.rfl⟩
  have hcut (r : ℚ) := hle _ (hH (measurableSet_Ioi (a := (r:ℝ))))
  choose B hB he using hcut
  let D := {z : (ℝ≥0 × Ω) × X | ∀ r : ℚ, (r:ℝ) < H z ↔ z ∈ B r}
  letI : MeasurableSpace ((ℝ≥0 × Ω) × X) := m
  have hm : Measurable (fun z : D => H z.val) := by
    change @Measurable D ℝ _ (borel ℝ) (fun z : D => H z.val)
    rw [Real.borel_eq_generateFrom_Ioi_rat]
    apply measurable_generateFrom
    rintro _ hu
    obtain ⟨r,hr⟩ := mem_iUnion.mp hu
    obtain rfl := mem_singleton_iff.mp hr
    exact ⟨B r,hB r,Set.ext fun z => (z.2 r).symm⟩
  obtain ⟨K,hK,hEq⟩ := hm.exists_eq_measurable_comp
  refine ⟨K,hK,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  intro t ht x
  have hD : ((t,ω),x) ∈ D := fun r => hw r t ht x
  exact congrFun hEq ⟨((t,ω),x),hD⟩

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))}
  [IsSFiniteKernel N] {w : ℝ → ℝ≥0∞} {α c T B : ℝ}

private lemma sampleConvolution_zero_time (x : Fin d → ℝ)
    (K : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ) (ω : Ω) : sampleConvolution N α w (0,x) K ω = 0 := by
  simp [sampleConvolution,link,show ∀ z : ℝ, ¬(0 < z ∧ z < 0) from fun _ h => lt_asymm h.1 h.2]

private lemma raw_mild_version {H : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ}
    (hH : Measurable[(usualAugmentation (positiveNoiseFiltration N) P).predictable.prod inferInstance] H)
    (hb : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∫⁻ ω, ‖H ((t,ω),x)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (g : ℝ × (Fin d → ℝ) → ℝ)
    (he : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∀ᵐ ω ∂P,
      H ((t,ω),x) = g (t,x) + sampleConvolution N α w (t,x) H ω) :
    ∃ K : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ,
      Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance] K ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0), 0 < t → ∀ x, H ((t,ω),x)=K ((t,ω),x)) ∧
      (∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∫⁻ ω, ‖K ((t,ω),x)‖ₑ ∂P ≤ ENNReal.ofReal B) ∧
      ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∀ᵐ ω ∂P,
        K ((t,ω),x) = (if (t:ℝ)=0 then 0 else g (t,x)) + sampleConvolution N α w (t,x) K ω := by
  obtain ⟨L,hL,hraw⟩ := exists_raw_predictable_version (positiveNoiseFiltration N) P hH
  let K := fun v : (ℝ≥0 × Ω) × (Fin d → ℝ) => if v.1.1 = 0 then 0 else L v
  have hK : Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance] K := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (positiveNoiseFiltration N).predictable
    have hs : MeasurableSet {v : ℝ≥0 × Ω | v.1=0} := by
      exact measurableSet_predictable_singleton_bot_prod (𝓕 := positiveNoiseFiltration N) MeasurableSet.univ
        |> fun h => h.congr (by ext v; simp)
    exact Measurable.ite (hs.preimage measurable_fst) measurable_const hL
  have hk : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0), 0 < t → ∀ x, H ((t,ω),x)=K ((t,ω),x) :=
    hraw.mono fun ω h t ht x => by simpa only [K,ite_eq_right ht.ne'] using h t ht x
  refine ⟨K,hK,hk,?_,?_⟩
  · intro t x ht
    by_cases hz : t=0
    · subst t; simp [K]
    · exact (lintegral_congr_ae (hk.mono fun ω h => congrArg (‖·‖ₑ) (h t (lt_of_le_of_ne zero_le (Ne.symm hz)) x).symm)).le.trans (hb t x ht)
  · intro t x ht
    by_cases hz : t=0
    · subst t; simp [K,sampleConvolution_zero_time]
    · have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm hz)
      filter_upwards [hk,he t x ht] with ω h e
      have hI : sampleConvolution N α w (t,x) H ω = sampleConvolution N α w (t,x) K ω := by
        have hz' (z : Atom (Fin d → ℝ)) : (link heat w 0 (t,x) z).toReal * H ((z.1.toNNReal,ω),z.2.1) =
            (link heat w 0 (t,x) z).toReal * K ((z.1.toNNReal,ω),z.2.1) := by
          by_cases hr : 0 < z.1
          · rw [h _ (Real.toNNReal_pos.mpr hr)]
          · simp [link,hr]
        simp only [sampleConvolution,hz']
      rw [← h t hpos x,e,hI,ite_eq_right (show (t:ℝ) ≠ 0 from (show 0 < (t:ℝ) from hpos).ne')]

/-- Uniqueness up to modification in the manuscript's usual augmentation,
for any two jointly predictable cutoff solutions with bounded first moments. -/
theorem ae_eq_of_usual_predictable_cutoff_mild (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    {H J : (ℝ≥0 × Ω) × (Fin d → ℝ) → ℝ}
    (hH : Measurable[(usualAugmentation (positiveNoiseFiltration N) P).predictable.prod inferInstance] H)
    (hJ : Measurable[(usualAugmentation (positiveNoiseFiltration N) P).predictable.prod inferInstance] J)
    (hB : 0 ≤ B)
    (hbH : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∫⁻ ω, ‖H ((t,ω),x)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (hbJ : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∫⁻ ω, ‖J ((t,ω),x)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (g : ℝ × (Fin d → ℝ) → ℝ)
    (heH : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∀ᵐ ω ∂P, H ((t,ω),x) = g (t,x) + sampleConvolution N α w (t,x) H ω)
    (heJ : ∀ (t : ℝ≥0) x, (t:ℝ) ≤ T → ∀ᵐ ω ∂P, J ((t,ω),x) = g (t,x) + sampleConvolution N α w (t,x) J ω)
    (t : ℝ≥0) (x : Fin d → ℝ) (ht : (t:ℝ) ≤ T) : ∀ᵐ ω ∂P, H ((t,ω),x) = J ((t,ω),x) := by
  by_cases hz : t=0
  · subst t
    filter_upwards [heH 0 x ht,heJ 0 x ht] with ω e f
    simpa only [NNReal.coe_zero,sampleConvolution_zero_time,add_zero] using e.trans
      (by simpa only [NNReal.coe_zero,sampleConvolution_zero_time,add_zero] using f.symm)
  obtain ⟨K,hK,eh,bh,ek⟩ := raw_mild_version hH hbH g heH
  obtain ⟨L,hL,ej,bj,el⟩ := raw_mild_version hJ hbJ g heJ
  have e := ae_eq_of_predictable_cutoff_mild hN hw hc hm hK hL hB bh bj
    (fun q => if q.1=0 then 0 else g q) ek el t x ht
  have hp := lt_of_le_of_ne (show 0 ≤ t from zero_le) (Ne.symm hz)
  filter_upwards [e,eh,ej] with ω he h1 h2 using (h1 t hp x).trans (he.trans (h2 t hp x).symm)

end StablePAM
