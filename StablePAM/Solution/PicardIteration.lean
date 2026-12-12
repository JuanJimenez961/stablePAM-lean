import StablePAM.LargeMarks.CompensatedMarkExpansion
/-! The compensated Picard iterates of a finite-first-mass cutoff. Their
partial sums converge in L¹ uniformly in space and on finite horizons. -/
open MeasureTheory ProbabilityTheory ENNReal Filter Set
open scoped Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α c : ℝ} {w : ℝ → ℝ≥0∞}
attribute [local irreducible] sol solK signedLargeTerm compensatedCoefficient

noncomputable def cutoffPicard (w : ℝ → ℝ≥0∞) (c : ℝ) (k : ℕ) (m : Measure (Atom (Fin d → ℝ)))
    (q : ℝ × (Fin d → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (k+1), signedLargeTerm heat w (fun _ => 1) 0 0 m c i q

private lemma signed_zero_index (m : Measure (Atom (Fin d → ℝ))) [SFinite m] (q : ℝ × (Fin d → ℝ)) :
    signedLargeTerm heat w (fun _ => 1) 0 0 m c 0 q = 1 := by
  simp [signedLargeTerm,timeFactor,largePositiveTerm_zero,sol_zero]

theorem cutoffPicard_zero (m : Measure (Atom (Fin d → ℝ))) [SFinite m] (q : ℝ × (Fin d → ℝ)) :
    cutoffPicard w c 0 m q = 1 := by simp [cutoffPicard,signed_zero_index]

theorem cutoffPicard_succ (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, let f := fun z : Atom (Fin d → ℝ) =>
        (link heat w 0 q z).toReal * cutoffPicard w c k (N ω) (z.1,z.2.1)
      Integrable f (N ω) ∧ Integrable f (intensity d α) ∧
      cutoffPicard w c (k+1) (N ω) q = 1 + ((∫ z, f z ∂N ω) - ∫ z, f z ∂intensity d α) := by
  have hf (j) : ∀ᵐ ω ∂P, largePositiveTerm heat w 0 (fun _ => 1) 0 0 (N ω) j q ≠ ∞ := by
    have h := lintegral_largePositiveTerm heat w 0 (fun _ => 1) hN isTransitionDensity_heat hw
      (isHarmonic_one 0) 0 hc hm (0 : Measure (Atom (Fin d → ℝ))) j q hq
    rw [sol_zero,mul_one] at h
    exact (ae_lt_top (measurable_largePositiveTerm heat w 0 (fun _ => 1) measurable_heat hw
      measurable_const 0 0 j q) (h.trans_ne ENNReal.ofReal_ne_top)).mono fun _ he => he.ne
  filter_upwards [ae_all_iff.mpr hf] with ω hf
  let V := signedLargeTerm heat w (fun _ => 1) 0 0 (N ω) c
  let G := fun (j : ℕ) (z : Atom (Fin d → ℝ)) => (link heat w 0 q z).toReal * V j (z.1,z.2.1)
  have hK (z : Atom (Fin d → ℝ)) : mediumWeight (solK heat w 0 0) w q z = link heat w 0 q z := by
    simp only [mediumWeight,link,solK_zero]
  have hj (j) : Integrable (G j) (N ω) ∧ Integrable (G j) (intensity d α) ∧
      V (j+1) q = (∫ z, G j z ∂N ω) - ∫ z, G j z ∂intensity d α := by
    simpa only [G,V,hK,intensity] using signedLargeTerm_recursion heat w (fun _ => 1) 0 0 (N ω)
      isTransitionDensity_heat hw (isHarmonic_one 0) hc hm q hq hf j
  intro k
  have he (z) : (link heat w 0 q z).toReal * cutoffPicard w c k (N ω) (z.1,z.2.1) =
      ∑ j ∈ Finset.range (k+1), G j z := by simp only [cutoffPicard,G,V,Finset.mul_sum]
  dsimp only
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => (hj j).1),integrable_finsetSum _ (fun j _ => (hj j).2.1),?_⟩
  rw [integral_finsetSum _ (fun j _ => (hj j).1),integral_finsetSum _ (fun j _ => (hj j).2.1),
    ← Finset.sum_sub_distrib]
  change (∑ j ∈ Finset.range (k+1+1), V j q) = _
  rw [Finset.sum_range_succ',show V 0 q = 1 from signed_zero_index _ _,add_comm]
  exact congrArg (1+·) (Finset.sum_congr rfl fun j _ => (hj j).2.2)

private noncomputable def picardMajor (b : ℝ) (n : ℕ) :=
  ∑ ij ∈ Finset.antidiagonal n, b^ij.1 / ij.1.factorial * (b^ij.2 / ij.2.factorial)

private lemma summable_picardMajor {b : ℝ} (hb : 0 ≤ b) : Summable (picardMajor b) := by
  let f := fun j : ℕ => b^j / j.factorial
  have hf : HasSum f (Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hnon (j) : 0 ≤ f j := by dsimp only [f]; positivity
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hprod := hf.summable.mul_of_nonneg hf.summable hnon hnon
  have hσ := e.summable_iff.mpr hprod
  unfold picardMajor
  conv => enter [1, n]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  exact hσ.sigma' fun n => (hasSum_fintype _).summable

/-- Uniform convergence in the unweighted first-moment norm, hence also after
multiplication by exp(-θt) for θ ≥ 0. The same majorant works at every endpoint. -/
theorem cutoffPicard_uniform_L1 (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (T : ℝ) (hT : 0 ≤ T) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ k (q : ℝ × (Fin d → ℝ)), 0 ≤ q.1 → q.1 ≤ T →
      eLpNorm (fun ω => cutoffPicard w c k (N ω) q - (sol heat w 0 (fun _ => 1) c (N ω) q).toReal) 1 P ≤
        ENNReal.ofReal (E k) := by
  let D := picardMajor (c*T)
  have hD : Summable D := summable_picardMajor (mul_nonneg hc hT)
  refine ⟨fun k => ∑' i, D (i+(k+1)),?_,?_⟩
  · exact (tendsto_sum_nat_add D).comp (tendsto_add_atTop_nat 1)
  intro k q hq ht
  have h := large_mark_expansion_L1 hN (I := ∅) (J := univ) MeasurableSet.empty MeasurableSet.univ
    (by simp) hw (cs := 0) le_rfl hc (by simp) (by simpa using hm) q hq
  obtain ⟨U,L,hU,hUn,habs,hs,heL⟩ := h
  have em (ω : Ω) : (N ω).restrict (markSet (X := Fin d → ℝ) (∅ : Set ℝ)) = 0 := by simp [markSet]
  have eu (ω : Ω) : (N ω).restrict (markSet (X := Fin d → ℝ) (univ : Set ℝ)) = N ω := by simp [markSet]
  simp only [em,eu,zero_add] at hU heL
  let V := compensatedCoefficient (c*q.1) U
  have hnorm (i : ℕ) : ‖V i‖ ≤ D i := by
    unfold V compensatedCoefficient
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro ij _
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg (mul_nonneg hc hq),
      abs_of_nonneg (Nat.cast_nonneg _),hUn]
    gcongr
  have hv (i : ℕ) : ∀ᵐ ω ∂P, V i ω = signedLargeTerm heat w (fun _ => 1) 0 0 (N ω) c i q := by
    let A := fun ij : ℕ × ℕ => (-(c*q.1))^ij.1 / (ij.1.factorial:ℝ)
    have he := Lp.coeFn_fun_finsetSum (Finset.antidiagonal i) (fun ij : ℕ × ℕ => A ij • U ij.2)
    have hsm (ij : ℕ × ℕ) := Lp.coeFn_smul (A ij) (U ij.2)
    filter_upwards [he,ae_all_iff.mpr hsm,ae_all_iff.mpr hU] with ω e es eu
    unfold V compensatedCoefficient
    change (∑ ij ∈ Finset.antidiagonal i, A ij • U ij.2) ω = _
    rw [e]
    unfold signedLargeTerm
    apply Finset.sum_congr rfl
    intro ij _
    simp only [es ij,Pi.smul_apply,smul_eq_mul,eu,ENNReal.toReal_mul,timeFactor,max_eq_left hq,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hq _) (Nat.cast_nonneg _))]
    dsimp only [A]
    rw [show -(c*q.1) = (-c)*q.1 by ring,mul_pow]
    ring
  let S := ∑ j ∈ Finset.range (k+1), V j
  have hS := Lp.coeFn_fun_finsetSum (Finset.range (k+1)) V
  have eq : (fun ω => cutoffPicard w c k (N ω) q - (sol heat w 0 (fun _ => 1) c (N ω) q).toReal) =ᵐ[P] (fun ω => (S-L : Lp ℝ 1 P) ω) := by
    filter_upwards [hS,Lp.coeFn_sub S L,ae_all_iff.mpr hv,heL] with ω e es ev eL
    simp only [es,Pi.sub_apply,S,e,ev,eL,cutoffPicard]
  rw [eLpNorm_congr_ae eq,← Lp.eNorm_def]
  have hh : S + ∑' i, V (i+(k+1)) = L := (hs.summable.sum_add_tsum_nat_add (k+1)).trans hs.tsum_eq
  have heq : S-L = -(∑' i, V (i+(k+1))) := by rw [← hh]; abel
  rw [heq,← ofReal_norm,norm_neg]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : Summable fun i => ‖V (i+(k+1))‖ := (summable_nat_add_iff (k+1)).mpr habs
  exact (norm_tsum_le_tsum_norm h₁).trans (h₁.tsum_le_tsum (fun i => hnorm _) ((summable_nat_add_iff _).mpr hD))
end StablePAM
