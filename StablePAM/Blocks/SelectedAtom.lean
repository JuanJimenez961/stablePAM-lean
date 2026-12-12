import StablePAM.Blocks.SingleAtomLaw

/-! Measurable extraction of an atom from a singleton Euclidean configuration. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

/-- A coordinate statistic with the prescribed value on every Dirac measure. -/
noncomputable def atomCoordinate {S : Type*} [MeasurableSpace S] (f : S → ℝ) (m : Measure S) : ℝ :=
  (∫⁻ p, ENNReal.ofReal (f p) ∂m).toReal - (∫⁻ p, ENNReal.ofReal (-f p) ∂m).toReal

lemma measurable_atomCoordinate {S : Type*} [MeasurableSpace S] {f : S → ℝ} (hf : Measurable f) :
    Measurable (atomCoordinate f) :=
  (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.sub
    (Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal

@[simp] lemma atomCoordinate_dirac {S : Type*} [MeasurableSpace S] {f : S → ℝ}
    (hf : Measurable f) (p : S) : atomCoordinate f (Measure.dirac p) = f p := by
  unfold atomCoordinate
  rw [lintegral_dirac' _ hf.ennreal_ofReal,lintegral_dirac' _ (show Measurable (fun p => ENNReal.ofReal (-f p)) from hf.neg.ennreal_ofReal)]
  by_cases h : 0≤f p
  · rw [ENNReal.toReal_ofReal h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]; simp
  · have h' := le_of_not_ge h
    rw [ENNReal.ofReal_of_nonpos h',ENNReal.toReal_ofReal (neg_nonneg.mpr h')]; simp

noncomputable def selectedAtom {d : ℕ} (m : Measure (Atom (Fin d → ℝ))) : Atom (Fin d → ℝ) :=
  (atomCoordinate Prod.fst m, (fun i => atomCoordinate (fun p => p.2.1 i) m),
    atomCoordinate (fun p => p.2.2) m)

lemma measurable_selectedAtom {d : ℕ} : Measurable (selectedAtom (d := d)) := by
  apply Measurable.prodMk (measurable_atomCoordinate measurable_fst)
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => measurable_atomCoordinate (by fun_prop)
  · exact measurable_atomCoordinate (by fun_prop)

@[simp] lemma selectedAtom_dirac {d : ℕ} (p : Atom (Fin d → ℝ)) : selectedAtom (Measure.dirac p)=p := by
  have h (i : Fin d) := atomCoordinate_dirac (show Measurable (fun p : Atom (Fin d → ℝ) => p.2.1 i) by fun_prop) p
  have z := atomCoordinate_dirac (show Measurable (fun p : Atom (Fin d → ℝ) => p.2.2) by fun_prop) p
  simp only [selectedAtom,atomCoordinate_dirac measurable_fst,h,z]

private noncomputable def oneWindowKernel {S : Type*} [MeasurableSpace S] : Kernel (Measure S) S where
  toFun m := if m univ=1 then m else 0
  measurable' := Measurable.ite (Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)) measurable_id measurable_const

private instance {S : Type*} [MeasurableSpace S] : IsFiniteKernel (oneWindowKernel (S := S)) where
  exists_univ_le := ⟨1,ENNReal.one_lt_top,fun m => by
    change (if m univ=1 then m else 0) univ ≤ 1
    split_ifs with h <;> simp [*]⟩

private lemma measurable_evaluated_singleton {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (g : Measure S → S) (hg : Measurable g) :
    Measurable (fun m => oneWindowKernel m {g m}) := by
  let D : Set (Measure S × S) := {v | g v.1=v.2}
  have hD : MeasurableSet D := measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd
  have H := Measurable.lintegral_kernel_prod_right' (κ := oneWindowKernel) ((measurable_const : Measurable (fun _ : Measure S × S => (1:ℝ≥0∞))).indicator hD)
  convert H using 1; funext m
  have e : (fun p => D.indicator (fun _ => (1:ℝ≥0∞)) (m,p)) =
      ({g m}:Set S).indicator (fun _ => 1) := by funext p; by_cases hp : p=g m <;> simp [D,indicator,hp,eq_comm]
  rw [e,lintegral_indicator_const (measurableSet_singleton _),one_mul]

/-- On the event that a prescribed window contains exactly one atom, that point is
recovered measurably and its singleton has mass at least one under the full noise. -/
theorem ae_selectedAtom_of_count_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))}
    {μ : Measure (Atom (Fin d → ℝ))} (hN : SatisfiesMecke N P μ)
    {A : Set (Atom (Fin d → ℝ))} (hA : MeasurableSet A) (hfin : μ A≠⊤) :
    ∀ᵐ ω ∂P, N ω A=1 → selectedAtom ((N ω).restrict A) ∈ A ∧
      1 ≤ N ω {selectedAtom ((N ω).restrict A)} := by
  let g := selectedAtom (d := d)
  let E : Set (Measure (Atom (Fin d → ℝ))) := {m | g m ∈ A ∧ 1 ≤ oneWindowKernel m {g m}}
  have hm : MeasurableSet E := (hA.preimage measurable_selectedAtom).inter
    (measurableSet_le measurable_const (measurable_evaluated_singleton g measurable_selectedAtom))
  have hpoint (p) (hp : p∈A) : Measure.dirac p∈E := by
    change selectedAtom (Measure.dirac p) ∈ A ∧ 1 ≤ (if Measure.dirac p univ=1 then Measure.dirac p else 0) {selectedAtom (Measure.dirac p)}
    simp [hp]
  have hres : Measurable (fun ω => (N ω).restrict A) := (measurable_restrict_measure hA).comp N.measurable
  have hEq := congrArg (fun M : Measure (Measure (Atom (Fin d → ℝ))) => M Eᶜ) (single_atom_restriction_law hN hA hfin)
  simp only [Measure.restrict_apply hm.compl,smul_apply,Measure.map_apply Measure.measurable_dirac hm.compl] at hEq
  rw [Measure.restrict_apply (Measure.measurable_dirac hm.compl),
    (show Measure.dirac ⁻¹' Eᶜ ∩ A = ∅ from eq_empty_iff_forall_notMem.mpr fun p h => h.1 (hpoint p h.2)),measure_empty,
    smul_zero] at hEq
  have hs : MeasurableSet {m : Measure (Atom (Fin d → ℝ)) | m univ=1} := Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  rw [Measure.map_apply hres (hm.compl.inter hs)] at hEq
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hEq] with ω hω ha
  have hm' : (N ω).restrict A∈E := by
    by_contra hn
    exact hω ⟨hn,by simpa only [mem_ofPred_eq,Measure.restrict_apply_univ] using ha⟩
  have h := hm'.2
  change 1 ≤ (if ((N ω).restrict A) univ=1 then (N ω).restrict A else 0) {g ((N ω).restrict A)} at h
  rw [Measure.restrict_apply_univ,ite_eq_left ha] at h
  exact ⟨hm'.1,h.trans (Measure.restrict_le_self _)⟩


/-- The probability of one atom in each window with any jointly measurable
constraint on the two selected points. -/
theorem probability_selected_pair {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {μ : Measure (Atom (Fin d → ℝ))} [SigmaFinite μ] (hN : SatisfiesMecke N P μ)
    {A B : Set (Atom (Fin d → ℝ))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAf : μ A ≠ ⊤) (hBf : μ B ≠ ⊤) (hd : μ (A∩B)=0)
    {D : Set (Atom (Fin d → ℝ) × Atom (Fin d → ℝ))} (hD : MeasurableSet D) :
    P {ω | N ω A=1 ∧ N ω B=1 ∧
        (selectedAtom ((N ω).restrict A),selectedAtom ((N ω).restrict B)) ∈ D}
    = (ENNReal.ofReal (Real.exp (-(μ A).toReal))*ENNReal.ofReal (Real.exp (-(μ B).toReal))) *
        ((μ.restrict A).prod (μ.restrict B)) D := by
  let read := Prod.map (selectedAtom (d := d)) (selectedAtom (d := d))
  have hr : Measurable read := measurable_selectedAtom.prodMap measurable_selectedAtom
  have hmS : MeasurableSet {m : Measure (Atom (Fin d → ℝ)) | m univ=1} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  have hres : Measurable (fun ω => ((N ω).restrict A,(N ω).restrict B)) :=
    (((measurable_restrict_measure hA).comp N.measurable).prodMk ((measurable_restrict_measure hB).comp N.measurable))
  have e := congrArg (fun M : Measure (Measure (Atom (Fin d → ℝ)) × Measure (Atom (Fin d → ℝ))) => M (read ⁻¹' D))
    (pair_single_atom_restriction_law hN hA hB hAf hBf hd)
  simp only [Measure.restrict_apply (hr hD),Measure.map_apply hres ((hr hD).inter (hmS.prod hmS)),smul_apply,
    Measure.map_apply (Measure.measurable_dirac.prodMap Measure.measurable_dirac) (hr hD),smul_eq_mul] at e
  have ed : Prod.map Measure.dirac Measure.dirac ⁻¹' (read ⁻¹' D)=D := by ext ⟨x,y⟩; simp [read,Prod.map]
  rw [ed] at e
  convert e using 2
  ext ω; simp [read,and_comm,and_left_comm]

end StablePAM
