import StablePAM.Solution.Stationary
import StablePAM.Solution.TwoSources
import StablePAM.LargeMarks.LargeMarkSeries
import StablePAM.LargeMarks.MarkIndependence

/-! Grouping the positive series by its number of large atoms, and conditional
first moments for a fixed small-atom configuration. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {X : Type*} [MeasurableSpace X]
  (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (l : ℝ) (g : ℝ × X → ℝ≥0∞)

/-- The j-th unmixed large-mark coefficient, summed over all possible numbers
of small atoms. Only the small-mark damping is included in the coefficient. -/
noncomputable def largePositiveTerm (cs : ℝ) (m n : Measure (Atom X)) (j : ℕ) (q : ℝ × X) :=
  ENNReal.ofReal (Real.exp (-(cs*(q.1-l)))) * ∑' k, chain₂ ρ w l g m n k j q

/-- The positive large-mark expansion holds for every pair of s-finite configurations. -/
theorem sol_eq_tsum_largePositiveTerm (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) (m n : Measure (Atom X)) [SFinite m] [SFinite n]
    (q : ℝ × X) : sol ρ w l g (cs+cl) (m+n) q = ENNReal.ofReal (Real.exp (-(cl*(q.1-l)))) *
      ∑' j, largePositiveTerm ρ w l g cs m n j q := by
  unfold sol largePositiveTerm
  rw [tsum_chain_add ρ w l g hρ hw hg,ENNReal.tsum_mul_left,
    tsum_comm (f := fun j k => chain₂ ρ w l g m n k j q),← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {lam : Measure X} [SFinite lam]
  {ν : Measure ℝ} [SFinite ν]

lemma measurable_largePositiveTerm (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs : ℝ) (m : Measure (Atom X)) [SFinite m]
    (j : ℕ) (q : ℝ × X) : Measurable fun ω => largePositiveTerm ρ w l g cs m (N ω) j q := by
  apply Measurable.const_mul
  apply Measurable.tsum
  intro k
  exact (measurable_chain₂_kernel ρ w l g hρ hw hg m N k j).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))

lemma measurable_chain₂_two_kernels (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (M : Kernel Ω (Atom X)) [IsSFiniteKernel M]
    (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] (k j : ℕ) :
    Measurable fun u : (ℝ × X) × Ω => chain₂ ρ w l g (M u.2) (N u.2) k j u.1 := by
  have hl : Measurable fun v : ((ℝ × X) × Ω) × Atom X => link ρ w l v.1.1 v.2 :=
    (measurable_link ρ w l hρ hw).comp
      (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => (v.1.1, v.2))
  have hpos : Measurable fun v : ((ℝ × X) × Ω) × Atom X => ((v.2.1, v.2.2.1), v.1.2) := by
    fun_prop
  have step (K : Kernel Ω (Atom X)) [IsSFiniteKernel K] : ∀ f : ℝ × X → Ω → ℝ≥0∞, (Measurable fun u : (ℝ × X) × Ω => f u.1 u.2) →
      Measurable fun u : (ℝ × X) × Ω =>
        ∫⁻ p, link ρ w l u.1 p * f (p.1, p.2.1) u.2 ∂(K u.2) := by
    intro f hf
    have h := Measurable.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)
      (f := fun v : ((ℝ × X) × Ω) × Atom X => link ρ w l v.1.1 v.2 * f (v.2.1, v.2.2.1) v.1.2)
      (hl.mul (hf.comp hpos))
    simpa only [Kernel.comap_apply] using h
  refine nat_two_induction
    (motive := fun k j => Measurable fun u : (ℝ × X) × Ω => chain₂ ρ w l g (M u.2) (N u.2) k j u.1)
    ?_ ?_ ?_ ?_ k j
  · simp only [chain₂_zero_zero]
    exact hg.comp measurable_fst
  · intro k ih
    simp only [chain₂_succ_zero]
    exact step M (fun q ω => chain₂ ρ w l g (M ω) (N ω) k 0 q) ih
  · intro j ih
    simp only [chain₂_zero_succ]
    exact step N (fun q ω => chain₂ ρ w l g (M ω) (N ω) 0 j q) ih
  · intro k j ih1 ih2
    simp only [chain₂_succ_succ]
    exact (step M (fun q ω => chain₂ ρ w l g (M ω) (N ω) k (j + 1) q) ih1).add
      (step N (fun q ω => chain₂ ρ w l g (M ω) (N ω) (k + 1) j q) ih2)

/-- Conditional on the small configuration, the mean of the j-th positive
coefficient is the small field times the j-th exponential coefficient. -/
theorem lintegral_largePositiveTerm [MeasurableSingletonClass X]
    (hN : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam l g)
    (cs : ℝ) {cl : ℝ} (hcl : 0 ≤ cl) (hm : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl)
    (m : Measure (Atom X)) [SFinite m] (j : ℕ) (q : ℝ × X) (hq : l ≤ q.1) :
    ∫⁻ ω, largePositiveTerm ρ w l g cs m (N ω) j q ∂P =
      ENNReal.ofReal ((cl*(q.1-l))^j / j.factorial) * sol ρ w l g cs m q := by
  have hme (k : ℕ) : Measurable (fun ω => chain₂ ρ w l g m (N ω) k j q) :=
    (measurable_chain₂_kernel ρ w l g hρ.measurable hw hg.measurable m N k j).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  unfold largePositiveTerm sol
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum (fun k => (hme k).aemeasurable)]
  simp_rw [lintegral_chain₂ ρ w l g hN hρ hw hg m,hm,max_eq_left (sub_nonneg.mpr hq)]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_pow hcl,← ENNReal.ofReal_mul (pow_nonneg hcl _),
    mul_pow,mul_div_assoc,mul_left_comm]

/-- Measurability simultaneously in both configurations for s-finite input kernels. -/
lemma measurable_largePositiveTerm_two (hρ : Measurable fun u : ℝ × X × X => ρ u.1 u.2.1 u.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs : ℝ) (M N : Kernel Ω (Atom X))
    [IsSFiniteKernel M] [IsSFiniteKernel N] (j : ℕ) (q : ℝ × X) :
    Measurable fun ω => largePositiveTerm ρ w l g cs (M ω) (N ω) j q := by
  apply Measurable.const_mul
  apply Measurable.tsum
  intro k
  exact (measurable_chain₂_two_kernels ρ w l g hρ hw hg M N k j).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))

section Bands
variable {d : ℕ} {α : ℝ} {M : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel M]
  {v : ℝ → ℝ≥0∞} {I J : Set ℝ} {cs cl : ℝ} {t₀ : ℝ} {h : ℝ × (Fin d → ℝ) → ℝ≥0∞}

/-- The mean of the j-th term on the original noise. The two disjoint mark
sets may be arbitrary measurable bands with finite first mark moments. -/
theorem lintegral_largePositiveTerm_bands (hM : SatisfiesMecke M P (intensity d α))
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hIJ : Disjoint I J)
    (hw : Measurable v) (hg : IsHarmonic heat volume t₀ h) (hcs : 0 ≤ cs) (hcl : 0 ≤ cl)
    (hs : ∫⁻ z in I, v z ∂levyMeasure α = ENNReal.ofReal cs)
    (hl : ∫⁻ z in J, v z ∂levyMeasure α = ENNReal.ofReal cl)
    (j : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, largePositiveTerm heat v t₀ h cs ((M ω).restrict (markSet I)) ((M ω).restrict (markSet J)) j q ∂P =
      ENNReal.ofReal ((cl*(q.1-t₀))^j/j.factorial) * h q := by
  let A := markSet (X := Fin d → ℝ) I
  let B := markSet (X := Fin d → ℝ) J
  have hA : MeasurableSet A := measurableSet_markSet hI
  have hB : MeasurableSet B := measurableSet_markSet hJ
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun z hz hz' => Set.disjoint_left.mp hIJ hz hz')
  let K := fun S : Set (Atom (Fin d → ℝ)) => finitize ((intensity d α).restrict S)
  let f := fun m n => largePositiveTerm heat v t₀ h cs m n j q
  have hf := measurable_largePositiveTerm_two heat v t₀ h measurable_heat hw hg.measurable cs
    ((K A).comap Prod.fst measurable_fst) ((K B).comap Prod.snd measurable_snd) j q
  have hsplit := lintegral_pair_restrict_finitize hM hA hB hd f (by simpa only [Kernel.comap_apply] using hf)
  have hmS := satisfiesMecke_restrict hM hA
  have hmL := satisfiesMecke_restrict hM hB
  change SatisfiesMecke _ _ ((intensity d α).restrict (markSet I)) at hmS
  change SatisfiesMecke _ _ ((intensity d α).restrict (markSet J)) at hmL
  rw [intensity_restrict_markSet] at hmS hmL
  have hinner (ω : Ω) := lintegral_largePositiveTerm heat v t₀ h hmL isTransitionDensity_heat hw hg cs hcl hl
    ((M ω).restrict A) j q hq
  simp only [Kernel.restrict_apply] at hinner
  have hbase := lintegral_sol heat v t₀ h hmS isTransitionDensity_heat hw hg hcs hs q hq
  simp only [Kernel.restrict_apply] at hbase
  apply hsplit.trans
  change (∫⁻ ω, ∫⁻ u, largePositiveTerm heat v t₀ h cs ((M ω).restrict A) ((M u).restrict B) j q ∂P ∂P) = _
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hbase]

end Bands
end StablePAM
