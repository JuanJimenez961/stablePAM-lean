import StablePAM.LargeMarks.LargeCompensator
import StablePAM.LargeMarks.LargeMarkExpansion

/-! Identification of the signed polynomials with the compensated stochastic
recursion in the small-mark medium. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM

private lemma clock_cancellation (c : ℝ) (A B X : ℕ → ℕ → ℝ)
    (ha : ∀ j, A 0 j = X 0 (j+1))
    (hb : ∀ h, B h 0 = c * X (h+1) 0)
    (hc : ∀ h j, B h (j+1) + c*A (h+1) j = c*X (h+1) (j+1)) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (n+1), (-c)^ij.1 * X ij.1 ij.2 =
      (∑ ij ∈ Finset.antidiagonal n, (-c)^ij.1 * A ij.1 ij.2) -
      ∑ ij ∈ Finset.antidiagonal n, (-c)^ij.1 * B ij.1 ij.2 := by
  let D := fun h j => match j with
    | 0 => (0 : ℝ)
    | k+1 => (-c)^(h+1)*A (h+1) k
  have eqB (h j) : (-c)^h*B h j = -((-c)^(h+1)*X (h+1) j) + D h j := by
    cases j with
    | zero => simp [hb,D,pow_succ]; ring
    | succ j =>
      have he := hc h j
      dsimp only [D]
      rw [show B h (j+1) = c*X (h+1) (j+1) - c*A (h+1) j by linarith,pow_succ]
      ring
  have canc (k : ℕ) : (∑ ij ∈ Finset.antidiagonal k, (-c)^ij.1 * A ij.1 ij.2) =
      X 0 (k+1) + ∑ ij ∈ Finset.antidiagonal k, D ij.1 ij.2 := by
    cases k with
    | zero => simp [D,ha]
    | succ k =>
      rw [Finset.Nat.sum_antidiagonal_succ (f := fun ij => (-c)^ij.1*A ij.1 ij.2),
        Finset.Nat.sum_antidiagonal_succ' (f := fun ij => D ij.1 ij.2)]
      simp [D,ha]
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp_rw [eqB]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,canc]
  simp only [pow_zero,one_mul]
  ring

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [SFinite lam] {ν : Measure ℝ} [SFinite ν]
  (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞) (cs : ℝ)
  (m n : Measure (Atom X)) [SFinite m] [SFinite n]

noncomputable def signedLargeTerm (c : ℝ) (k : ℕ) (q : ℝ × X) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal k, (-c)^ij.1 *
    (timeFactor ij.1 q.1 * largePositiveTerm ρ w 0 g cs m n ij.2 q).toReal

private lemma integral_signed (Z : (ℝ × X) → (ℝ × X) → ℝ≥0∞)
    (hZ : Measurable (Function.uncurry Z)) (hw : Measurable w)
    (hU : ∀ j, Measurable (largePositiveTerm ρ w 0 g cs m n j)) (M : Measure (Atom X))
    (c : ℝ) (k : ℕ) (q : ℝ × X)
    (hfin : ∀ h j, weightedInsertion Z w M (largePositiveTerm ρ w 0 g cs m n j) h q ≠ ∞) :
    let f := fun z : Atom X => (mediumWeight Z w q z).toReal * signedLargeTerm ρ w g cs m n c k (z.1,z.2.1)
    Integrable f M ∧ ∫ z, f z ∂M = ∑ ij ∈ Finset.antidiagonal k, (-c)^ij.1 *
      (weightedInsertion Z w M (largePositiveTerm ρ w 0 g cs m n ij.2) ij.1 q).toReal := by
  let U := largePositiveTerm ρ w 0 g cs m n
  let G := fun (ij : ℕ × ℕ) (z : Atom X) => mediumWeight Z w q z * (timeFactor ij.1 z.1 * U ij.2 (z.1,z.2.1))
  have hG (ij) : Measurable (G ij) :=
    ((measurable_mediumWeight w hZ hw).comp (measurable_const.prodMk measurable_id)).mul
      (((measurable_timeFactor _).comp measurable_fst).mul ((hU _).comp (by fun_prop)))
  let F := fun (ij : ℕ × ℕ) (z : Atom X) => (-c)^ij.1*(G ij z).toReal
  have hi (ij) : Integrable (F ij) M :=
    (integrable_toReal_of_lintegral_ne_top (hG ij).aemeasurable (hfin ij.1 ij.2)).const_mul _
  have he (z : Atom X) : (mediumWeight Z w q z).toReal * signedLargeTerm ρ w g cs m n c k (z.1,z.2.1) =
      ∑ ij ∈ Finset.antidiagonal k, F ij z := by
    unfold signedLargeTerm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [F,G,ENNReal.toReal_mul,U]
    ring
  dsimp only
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun ij _ => hi ij),?_⟩
  rw [integral_finsetSum _ (fun ij _ => hi ij)]
  apply Finset.sum_congr rfl
  intro ij _
  dsimp only [F]
  rw [integral_const_mul,integral_toReal (hG ij).aemeasurable (ae_lt_top (hG ij) (hfin _ _))]
  rfl

/-- The signed polynomial satisfies the recursion against N minus its
compensator whenever the positive coefficients at the terminal point are finite.
Both integrals on the right are absolutely integrable. -/
theorem signedLargeTerm_recursion (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (hg : IsHarmonic ρ lam 0 g) {c : ℝ} (hc : 0 ≤ c) (hν : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (q : ℝ × X) (hq : 0 ≤ q.1) (hfin : ∀ j, largePositiveTerm ρ w 0 g cs m n j q ≠ ∞) (k : ℕ) :
    let μ := (volume : Measure ℝ).prod (lam.prod ν)
    let f := fun z : Atom X => (mediumWeight (solK ρ w cs m) w q z).toReal *
      signedLargeTerm ρ w g cs m n c k (z.1,z.2.1)
    Integrable f n ∧ Integrable f μ ∧ signedLargeTerm ρ w g cs m n c (k+1) q =
      (∫ z, f z ∂n) - ∫ z, f z ∂μ := by
  let Z := solK ρ w cs m
  let U := largePositiveTerm ρ w 0 g cs m n
  let μ := (volume : Measure ℝ).prod (lam.prod ν)
  let A := fun h j => weightedInsertion Z w n (U j) h q
  let B := fun h j => weightedInsertion Z w μ (U j) h q
  let V := fun h j => timeFactor h q.1 * U j q
  have hZ : Measurable (Function.uncurry Z) := measurable_solK ρ w hρ.measurable hw cs m
  have hU (j) : Measurable (U j) := by
    have hE : Measurable fun v : ℝ × X => ENNReal.ofReal (Real.exp (-(cs*(v.1-0)))) := by fun_prop
    exact hE.mul (Measurable.tsum fun i => measurable_chain₂ ρ w 0 g hρ.measurable hw hg.measurable m n i j)
  have hu (j) : U (j+1) q = ∫⁻ z, mediumWeight Z w q z * U j (z.1,z.2.1) ∂n :=
    largePositiveTerm_succ ρ w 0 m n hρ.measurable hw g hg.measurable cs j q
  have hV (h j) : V h j ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j)
  have hA (h j) : A h j ≠ ∞ := by
    apply ne_top_of_le_ne_top (hV h (j+1))
    change _ ≤ timeFactor h q.1 * U (j+1) q
    rw [hu,← lintegral_const_mul' (timeFactor h q.1) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 < q.1
    · change mediumWeight Z w q z * (timeFactor h z.1 * U j _) ≤ _
      rw [mul_left_comm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hz.2.le le_rfl) h)
        (Nat.cast_nonneg _)
    · simp [mediumWeight,hz]
  have hb (h) : B h 0 = ENNReal.ofReal c * V (h+1) 0 := by
    have e := weightedInsertion_comp_zero ρ w g cs m n hρ hw hg (ν := ν) h q hq
    rw [hν,mul_assoc] at e
    exact e
  have hbs (h j) : B h (j+1) + ENNReal.ofReal c * A (h+1) j = ENNReal.ofReal c * V (h+1) (j+1) := by
    have e := weightedInsertion_comp_succ ρ w g cs m n hρ hw hg (ν := ν) h j q
    dsimp only at e
    rw [hν,mul_assoc] at e
    exact e
  have hB (h j) : B h j ≠ ∞ := by
    cases j with
    | zero => rw [hb]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hV _ _)
    | succ i => exact (ENNReal.add_ne_top.mp ((hbs h i).trans_ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hV _ _)))).1
  have hA0 (j) : A 0 j = V 0 (j+1) := by
    unfold A V timeFactor weightedInsertion
    simp only [timeFactor,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul,hu]
  obtain ⟨h1,e1⟩ := integral_signed ρ w g cs m n Z hZ hw hU n c k q hA
  obtain ⟨h2,e2⟩ := integral_signed ρ w g cs m n Z hZ hw hU μ c k q hB
  refine ⟨h1,h2,?_⟩
  dsimp only
  rw [e1,e2]
  apply clock_cancellation c (fun h j => (A h j).toReal) (fun h j => (B h j).toReal)
    (fun h j => (V h j).toReal)
  · intro j; rw [hA0]
  · intro h; rw [hb,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
  · intro h j
    have e := congrArg ENNReal.toReal (hbs h j)
    simp only [ENNReal.toReal_add (hB _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA _ _)),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at e
    exact e

end StablePAM
