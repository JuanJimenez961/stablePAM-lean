import StablePAM.Blocks.ThinSetTools

/-! The bounded-set estimate for a spatial field using its conditional local approximants. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- Sigma-algebra of the noise over the open neighborhood of a mesh cell. -/
@[instance_reducible] noncomputable def gridNoiseSpace (N : Kernel Ω (Atom (Fin d → ℝ))) (L : ℝ) (j : Fin d → ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (N ω).restrict ((fun p : Atom (Fin d → ℝ) => p.2.1) ⁻¹' spatialGridEnlarged L j)) inferInstance

omit [IsSFiniteKernel N] in
lemma gridNoiseSpace_le (L : ℝ) (j : Fin d → ℤ) : gridNoiseSpace N L j ≤ mΩ :=
  ((measurable_restrict_measure ((measurableSet_spatialGridEnlarged L j).preimage (measurable_fst.comp measurable_snd))).comp N.measurable).comap_le

/-- The thin-set bound, in terms of a mean-zero spatial field, its uniform `q`-moment
and the one-cell localization error. The number of colors is derived from the geometry. -/
theorem thin_set_from_localization {μ : Measure (Atom (Fin d → ℝ))} [SigmaFinite μ]
    (hN : SatisfiesMecke N P μ) {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
    {L q M : ℝ} (hL : 0 < L) (hq : 1 < q) (hq2 : q ≤ 2) (hM : 0 ≤ M)
    {F : (Fin d → ℝ) → Ω → ℝ} (hF : Measurable (uncurry F))
    (hFI : ∀ x, Integrable (fun ω => |F x ω|^q) P) (hFm : ∀ x, (∫ ω, |F x ω|^q ∂P) ≤ M)
    (hFz : ∀ x, ∫ ω, F x ω ∂P = 0) {e : (Fin d → ℝ) → ℝ} (hei : IntegrableOn e E)
    (herr : ∀ j : Fin d → ℤ,
      let X := fun ω => ∫ x in E ∩ spatialGridCell L j, F x ω
      (∫ ω, |X ω-P[X | gridNoiseSpace N L j] ω| ∂P) ≤ ∫ x in E ∩ spatialGridCell L j, e x) :
    (∫ ω, |∫ x in E, F x ω| ∂P) ≤ (∫ x in E, e x) +
      (((3:ℝ)^d)^(q-1) * (2 * ((L^d)^(q-1) * M * volume.real E)))^(1/q) := by
  classical
  obtain ⟨s,hs⟩ := exists_grid_cover hL hEb
  let A (j : Fin d → ℤ) := E ∩ spatialGridCell L j
  let X (j : Fin d → ℤ) (ω : Ω) := ∫ x in A j, F x ω
  let m := gridNoiseSpace N L
  let Y (j : Fin d → ℤ) := P[X j | m j]
  have ha (j) : MeasurableSet (A j) := hE.inter (measurableSet_spatialGridCell L j)
  have hf (j) : volume (A j) < ⊤ := (measure_mono inter_subset_left).trans_lt hEb.measure_lt_top
  have hfins (j) : IsFiniteMeasure (volume.restrict (A j)) := ⟨by rw [Measure.restrict_apply_univ]; exact hf j⟩
  have hu : (⋃ j ∈ s, A j) = E := by
    ext x; constructor
    · intro hx; obtain ⟨j,_,hx⟩ := mem_iUnion₂.mp hx; exact hx.1
    · intro hx; obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (hs hx); exact mem_iUnion₂.mpr ⟨j,hj,hx,hx'⟩
  have hd : Set.PairwiseDisjoint (↑s) A := fun i _ j _ hij => (pairwiseDisjoint_spatialGridCell hL hij).mono inter_subset_right inter_subset_right
  have H (j) := spatial_integral_q_moment (μ := volume.restrict (A j)) hF hq hFI hFm
  have hX (j) : MemLp (X j) (ENNReal.ofReal q) P := (H j).1
  have hp : 1 ≤ ENNReal.ofReal q := by simpa using hq.le
  have hY (j) : MemLp (Y j) (ENNReal.ofReal q) P := (hX j).condExp hp
  have hmY (j) : Measurable (Y j) := stronglyMeasurable_condExp.measurable.mono (gridNoiseSpace_le L j) le_rfl
  have hq0 : 0 < q := by linarith
  have hpr (j) : Integrable (uncurry F) ((volume.restrict (A j)).prod P) := by
    let ν := volume.restrict (A j)
    have hLx (x) : MemLp (F x) (ENNReal.ofReal q) P := (integrable_norm_rpow_iff (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (by simp [hq0]) ENNReal.ofReal_ne_top).mp (by simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hFI x)
    have hprod : Integrable (fun v : (Fin d → ℝ) × Ω => |F v.1 v.2|^q) (ν.prod P) := by
      have hg : Measurable (fun v : (Fin d → ℝ) × Ω => |F v.1 v.2|^q) := (continuous_abs.measurable.comp hF).pow_const q
      apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
      refine ⟨ae_of_all _ hFI, (integrable_const M).mono' hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
      simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg (F x ω)) q)]
      exact hFm x
    have hs := integrable_norm_rpow_of_le (f := uncurry F) hF.aestronglyMeasurable (by norm_num : (0:ℝ)≤1) hq0.le hq.le (by simpa [uncurry,Real.norm_eq_abs] using hprod)
    exact (integrable_norm_iff hF.aestronglyMeasurable).mp (by simpa using hs)
  have hz (j) : ∫ ω, Y j ω ∂P = 0 := by
    rw [show (∫ ω, Y j ω ∂P) = ∫ ω, X j ω ∂P from integral_condExp (gridNoiseSpace_le L j)]
    dsimp [X]; rw [← integral_integral_swap (hpr j)]; simp [hFz]
  have hmoment (j) : (∫ ω, |Y j ω|^q ∂P) ≤ ((L^d)^(q-1)*M) * volume.real (A j) := by
    have h := integral_norm_condExp_rpow_le (m := m j) hq.le (f := X j) (by simpa [ENNReal.toReal_ofReal hq0.le] using (hX j).integrable_norm_rpow')
    have hcell : volume.real (A j) ≤ L^d := (measureReal_mono inter_subset_right (by rw [volume_spatialGridCell hL j]; simp)).trans_eq (by simp [Measure.real,volume_spatialGridCell hL j, ENNReal.toReal_ofReal (pow_nonneg hL.le d)])
    have hcell' := Real.rpow_le_rpow (measureReal_nonneg (μ := volume) (s := A j)) hcell (by linarith : 0 ≤ q-1)
    calc
      _ ≤ ∫ ω, |X j ω|^q ∂P := by simpa only [Y,Real.norm_eq_abs] using h
      _ ≤ (volume.real (A j))^(q-1) * (volume.real (A j)*M) := by simpa [X,measureReal_restrict_apply_univ] using (H j).2
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcell' (mul_nonneg (measureReal_nonneg (μ := volume) (s := A j)) hM)]
  have hind (k : Fin d → Fin 3) : iIndepFun ((s.filter (fun i => spatialGridColor i = k)).restrict Y) P := by
    let jset := s.filter (fun i => spatialGridColor i = k)
    let B (j : ↥jset) := (fun p : Atom (Fin d → ℝ) => p.2.1) ⁻¹' spatialGridEnlarged L j.val
    apply iIndepFun_condExp_restrict_noise hN B (fun j => (measurableSet_spatialGridEnlarged L j.val).preimage (measurable_fst.comp measurable_snd)) _ (fun j => X j.val)
    intro i j hij
    have hc := (Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp j.property).2.symm
    have he := (disjoint_spatialGridEnlarged_of_color hL hc (fun he => hij (Subtype.ext he))).preimage (fun p : Atom (Fin d → ℝ) => p.2.1)
    simp [B,he.inter_eq]
  have errSum : (∑ i ∈ s, ∫ ω, |X i ω - Y i ω| ∂P) ≤ ∫ x in E, e x := by
    apply (Finset.sum_le_sum fun i _ => herr i).trans_eq
    simpa only [hu,A] using (integral_biUnion_finset s (fun i _ => ha i) hd (fun i _ => hei.mono_set inter_subset_left)).symm
  have momSum : (∑ i ∈ s, ∫ ω, |Y i ω|^q ∂P) ≤ (L^d)^(q-1)*M*volume.real E := by
    apply (Finset.sum_le_sum fun i _ => hmoment i).trans_eq
    rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd (fun j _ => ha j) (fun j _ => (hf j).ne),hu]
  have Hfinal := colored_localization_bound s spatialGridColor hind hmY hq hq2 hY hz (fun i => (hX i).integrable hp) errSum momSum
  have hsplit : ∀ᵐ ω ∂P, ∫ x in E, F x ω = ∑ i ∈ s, X i ω := by
    filter_upwards [ae_all_iff.mpr (fun j => (hpr j).prod_left_ae)] with ω hω
    rw [← hu]; exact integral_biUnion_finset s (fun j _ => ha j) hd (fun j _ => hω j)
  rw [integral_congr_ae (hsplit.mono fun ω h => congrArg abs h)]
  simpa [Fintype.card_fun] using Hfinal

end StablePAM
