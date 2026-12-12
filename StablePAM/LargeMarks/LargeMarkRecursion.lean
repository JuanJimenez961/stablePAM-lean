import StablePAM.LargeMarks.PositiveMarkSeries
/-! Resolving the last large atom in a two-band ordered chain. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {X : Type*} [MeasurableSpace X]
  (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (l : ℝ)
  (m n : Measure (Atom X)) [SFinite m] [SFinite n]

private noncomputable def spanLink (h : ℕ) (q : ℝ × X) (z : Atom X) : ℝ≥0∞ :=
  if l < z.1 ∧ z.1 < q.1 then
    w z.2.2 * chain ρ w z.1 (kprof ρ z.1 z.2.1) m h q else 0

private lemma measurable_spanLink (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (h : ℕ) : Measurable fun v : (ℝ × X) × Atom X => spanLink ρ w l m h v.1 v.2 := by
  have hc := (measurable_chainK_kernel ρ w hρ hw (Kernel.const Unit m) h).comp
    (by fun_prop : Measurable fun v : (ℝ × X) × Atom X => (((v.2.1,v.2.2.1),v.1),()))
  have hset : MeasurableSet {v : (ℝ × X) × Atom X | l < v.2.1 ∧ v.2.1 < v.1.1} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  exact Measurable.ite hset ((hw.comp (by fun_prop : Measurable fun v : (ℝ × X) × Atom X => v.2.2.2)).mul hc) measurable_const

private noncomputable def spanIntegral (F : ℝ × X → ℝ≥0∞) (h : ℕ) (q : ℝ × X) :=
  ∫⁻ z, spanLink ρ w l m h q z * F (z.1,z.2.1) ∂n

private lemma measurable_spanIntegral (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) {F : ℝ × X → ℝ≥0∞} (hF : Measurable F) (h : ℕ) :
    Measurable (spanIntegral ρ w l m n F h) :=
  ((measurable_spanLink ρ w l m hρ hw h).mul (hF.comp (by fun_prop : Measurable fun v : (ℝ × X) × Atom X => (v.2.1,v.2.2.1)))).lintegral_prod_right'

private lemma spanIntegral_succ (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) {F : ℝ × X → ℝ≥0∞} (hF : Measurable F) (h : ℕ) (q : ℝ × X) :
    (∫⁻ p, link ρ w l q p * spanIntegral ρ w l m n F h (p.1,p.2.1) ∂m)
      = spanIntegral ρ w l m n F (h+1) q := by
  have hL := measurable_link ρ w l hρ hw
  have hS := measurable_spanLink ρ w l m hρ hw h
  have hJ : Measurable fun v : Atom X × Atom X => link ρ w l q v.1 *
      (spanLink ρ w l m h (v.1.1,v.1.2.1) v.2 * F (v.2.1,v.2.2.1)) :=
    (hL.comp (by fun_prop : Measurable fun v : Atom X × Atom X => (q,v.1))).mul
      ((hS.comp (by fun_prop : Measurable fun v : Atom X × Atom X => ((v.1.1,v.1.2.1),v.2))).mul
        (hF.comp (by fun_prop : Measurable fun v : Atom X × Atom X => (v.2.1,v.2.2.1))))
  have he (p : Atom X) := lintegral_const_mul (link ρ w l q p)
    ((hS.comp (measurable_const.prodMk measurable_id : Measurable fun z : Atom X => ((p.1,p.2.1),z))).mul
      (hF.comp (by fun_prop : Measurable fun z : Atom X => (z.1,z.2.1)))) (μ := n)
  unfold spanIntegral
  conv_lhs =>
    arg 2
    intro p
    exact (he p).symm
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  apply lintegral_congr
  intro z
  change (∫⁻ p, link ρ w l q p * (spanLink ρ w l m h (p.1,p.2.1) z * F (z.1,z.2.1)) ∂m) = _
  by_cases hz : l < z.1 ∧ z.1 < q.1
  · have hm : Measurable fun p : Atom X => link ρ w z.1 q p *
        chain ρ w z.1 (kprof ρ z.1 z.2.1) m h (p.1,p.2.1) :=
      ((measurable_link ρ w z.1 hρ hw).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_chain ρ w z.1 (kprof ρ z.1 z.2.1) hρ hw
          (measurable_kprof ρ hρ z.1 z.2.1) m h).comp (by fun_prop))
    simp only [spanLink,ite_eq_left hz,chain]
    rw [mul_right_comm (w z.2.2),← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro p
    unfold link
    split_ifs <;> simp_all <;> first | ac_rfl | grind
  · have e (p : Atom X) : link ρ w l q p * (spanLink ρ w l m h (p.1,p.2.1) z * F (z.1,z.2.1)) = 0 := by
      unfold link spanLink
      dsimp only
      split_ifs <;> simp_all <;> grind
    simp_rw [e]
    simp [spanLink,hz]

private lemma chain₂_last_large (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (g : ℝ × X → ℝ≥0∞) (hg : Measurable g) (k j : ℕ) (q : ℝ × X) :
    chain₂ ρ w l g m n k (j+1) q = ∑ ij ∈ Finset.antidiagonal k,
      spanIntegral ρ w l m n (chain₂ ρ w l g m n ij.2 j) ij.1 q := by
  let F := fun i => chain₂ ρ w l g m n i j
  have hf (i : ℕ) : Measurable (F i) := measurable_chain₂ ρ w l g hρ hw hg m n i j
  have e (i : ℕ) (q : ℝ × X) : spanIntegral ρ w l m n (F i) 0 q =
      ∫⁻ z, link ρ w l q z * F i (z.1,z.2.1) ∂n := rfl
  induction k generalizing q with
  | zero => simp [chain₂_zero_succ,spanIntegral,spanLink,chain,kprof,link]
  | succ k ih =>
    rw [chain₂_succ_succ,Finset.Nat.sum_antidiagonal_succ]
    simp_rw [ih]
    have hstep (ij : ℕ × ℕ) : Measurable fun z : Atom X =>
      spanIntegral ρ w l m n (F ij.2) ij.1 (z.1,z.2.1) :=
      (measurable_spanIntegral ρ w l m n hρ hw (hf ij.2) ij.1).comp (by fun_prop)
    have hlink : Measurable (link ρ w l q) := (measurable_link ρ w l hρ hw).comp
      (measurable_const.prodMk measurable_id)
    simp_rw [Finset.mul_sum]
    let G := fun (ij : ℕ × ℕ) (z : Atom X) => link ρ w l q z *
      spanIntegral ρ w l m n (F ij.2) ij.1 (z.1,z.2.1)
    have hg' (ij : ℕ × ℕ) : Measurable (G ij) := hlink.mul (hstep ij)
    change (∫⁻ z, ∑ ij ∈ Finset.antidiagonal k, G ij z ∂m) + _ = _
    rw [lintegral_finsetSum _ (fun ij _ => hg' ij), add_comm]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro ij _
    exact spanIntegral_succ ρ w l m n hρ hw (hf ij.2) ij.1 q


/-- Each positive coefficient is one more integral against the large-atom
configuration, with the point-source kernel of the frozen small configuration. -/
theorem largePositiveTerm_succ (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (g : ℝ × X → ℝ≥0∞) (hg : Measurable g) (cs : ℝ) (j : ℕ) (q : ℝ × X) :
    largePositiveTerm ρ w l g cs m n (j+1) q =
      ∫⁻ z, (if l < z.1 ∧ z.1 < q.1 then w z.2.2 * solK ρ w cs m (z.1,z.2.1) q else 0) *
        largePositiveTerm ρ w l g cs m n j (z.1,z.2.1) ∂n := by
  let F := fun i => chain₂ ρ w l g m n i j
  have hF (i) : Measurable (F i) := measurable_chain₂ ρ w l g hρ hw hg m n i j
  let K := fun h i (z : Atom X) => spanLink ρ w l m h q z * F i (z.1,z.2.1)
  have hK (h i) : Measurable (K h i) :=
    ((measurable_spanLink ρ w l m hρ hw h).comp
      (measurable_const.prodMk measurable_id : Measurable fun z : Atom X => (q,z))).mul
      ((hF i).comp (by fun_prop : Measurable fun z : Atom X => (z.1,z.2.1)))
  have hsum : ∑' k, chain₂ ρ w l g m n k (j+1) q = ∫⁻ z, ∑' h, ∑' i, K h i z ∂n := by
    simp_rw [chain₂_last_large ρ w l m n hρ hw g hg _ j q]
    rw [tsum_sum_antidiagonal]
    simp_rw [lintegral_tsum (fun h => (Measurable.tsum (hK h)).aemeasurable)]
    apply tsum_congr
    intro h
    exact (lintegral_tsum (fun i => (hK h i).aemeasurable)).symm
  unfold largePositiveTerm
  rw [hsum,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  by_cases hz : l < z.1 ∧ z.1 < q.1
  · simp only [K,spanLink,ite_eq_left hz,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    unfold solK sol
    rw [exp_split cs l z.1 q.1]
    dsimp only [F]
    ac_rfl
  · simp [K,spanLink,hz]

theorem largePositiveTerm_zero (g : ℝ × X → ℝ≥0∞) (cs : ℝ) (q : ℝ × X) :
    largePositiveTerm ρ w l g cs m n 0 q = sol ρ w l g cs m q := by
  have e (k : ℕ) (v : ℝ × X) : chain₂ ρ w l g m n k 0 v = chain ρ w l g m k v := by
    induction k generalizing v with
    | zero => simp only [chain₂_zero_zero,chain]
    | succ k ih => simp only [chain₂_succ_zero,chain,ih]
  simp only [largePositiveTerm,sol,e]

end StablePAM
