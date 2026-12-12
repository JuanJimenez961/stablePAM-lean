import StablePAM.LargeMarks.LargeMarkRecursion

/-! Homogeneity in the marks of the second band. Scaling only that band
bounds its entire positive tail by one power of the scaling factor. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {X : Type*} [MeasurableSpace X]
  (ρ : ℝ → X → X → ℝ≥0∞) (w W : ℝ → ℝ≥0∞) (l : ℝ) (g : ℝ × X → ℝ≥0∞)
  (m n : Measure (Atom X)) [SFinite m] [SFinite n] {e : ℝ≥0∞}

theorem chain₂_scale_large (hw : Measurable w) (hρ : Measurable fun v : ℝ × X × X => ρ v.1 v.2.1 v.2.2)
    (hW : Measurable W) (hg : Measurable g) (hs : ∀ᵐ z ∂m, w z.2.2 = W z.2.2)
    (hb : ∀ᵐ z ∂n, w z.2.2 = e * W z.2.2) (k j : ℕ) (q : ℝ × X) :
    chain₂ ρ w l g m n k j q = e^j * chain₂ ρ W l g m n k j q := by
  have step (M : Measure (Atom X)) (D C : ℝ≥0∞) (hwM : ∀ᵐ z ∂M, w z.2.2 = D * W z.2.2)
      (f F : ℝ × X → ℝ≥0∞) (hmF : Measurable F) (hf : ∀ u, f u = C * F u) (v : ℝ × X) :
      (∫⁻ z, link ρ w l v z * f (z.1,z.2.1) ∂M) = (D*C) * ∫⁻ z, link ρ W l v z * F (z.1,z.2.1) ∂M := by
    have hm : Measurable fun z : Atom X => link ρ W l v z * F (z.1,z.2.1) :=
      ((measurable_link ρ W l hρ hW).comp (measurable_const.prodMk measurable_id)).mul
        (hmF.comp (by fun_prop))
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr_ae
    filter_upwards [hwM] with z hz
    simp only [link,hf,hz]
    split_ifs <;> first | ac_rfl | simp
  have sm := hs.mono fun z h => h.trans (one_mul _).symm
  have hme := measurable_chain₂ ρ W l g hρ hW hg m n
  refine nat_two_induction (motive := fun k j => ∀ q, chain₂ ρ w l g m n k j q = e^j * chain₂ ρ W l g m n k j q)
    ?_ ?_ ?_ ?_ k j q
  · simp only [chain₂_zero_zero,pow_zero,one_mul,implies_true]
  · intro i ih v
    simp only [chain₂_succ_zero]
    simpa only [one_mul] using step m 1 (e^0) sm _ _ (hme i 0) ih v
  · intro j ih v
    simp only [chain₂_zero_succ,pow_succ']
    exact step n e (e^j) hb _ _ (hme 0 j) ih v
  · intro i j ih1 ih2 v
    simp only [chain₂_succ_succ,mul_add]
    apply congrArg₂ (·+·)
    · simpa only [one_mul] using step m 1 (e^(j+1)) sm _ _ (hme i (j+1)) ih1 v
    · simpa only [pow_succ'] using step n e (e^j) hb _ _ (hme (i+1) j) ih2 v

theorem sol_scale_large_bounds (hw : Measurable w) (hρ : Measurable fun v : ℝ × X × X => ρ v.1 v.2.1 v.2.2)
    (hW : Measurable W) (hg : Measurable g) (hs : ∀ᵐ z ∂m, w z.2.2 = W z.2.2)
    (hb : ∀ᵐ z ∂n, w z.2.2 = e * W z.2.2) (he : e ≤ 1) (cs c C : ℝ)
    (hc : 0 ≤ c) (q : ℝ × X) (hq : l ≤ q.1) :
    let base := ENNReal.ofReal (Real.exp (-(c*(q.1-l)))) * sol ρ w l g cs m q
    let full := sol ρ w l g (cs+c) (m+n) q
    base ≤ full ∧ full ≤ base + e * ENNReal.ofReal (Real.exp (C*(q.1-l))) * sol ρ W l g (cs+C) (m+n) q := by
  let U := largePositiveTerm ρ w l g cs m n
  let V := largePositiveTerm ρ W l g cs m n
  have hv (j) : U j q = e^j * V j q := by
    dsimp only [U,V,largePositiveTerm]
    simp_rw [chain₂_scale_large ρ w W l g m n hw hρ hW hg hs hb _ j q, ENNReal.tsum_mul_left]
    ac_rfl
  have d0 : ENNReal.ofReal (Real.exp (-(c*(q.1-l)))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr hq))))
  have hpos : (∑' j : ℕ, U (j+1) q) ≤ e * (∑' j : ℕ, V j q) := by
    rw [← ENNReal.tsum_mul_left]
    apply (tsum_le_tsum ?_).trans (Summable.tsum_le_tsum_of_inj (fun j : ℕ => j+1)
      (fun _ _ h => Nat.succ.inj h) (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable CompleteLattice.summable)
    intro j
    change U (j+1) q ≤ e * V (j+1) q
    rw [hv,pow_succ]
    exact mul_le_mul' (mul_le_of_le_one_left' (pow_le_one' he j)) le_rfl
  have heC : ENNReal.ofReal (Real.exp (C*(q.1-l))) * ENNReal.ofReal (Real.exp (-(C*(q.1-l)))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one]
  dsimp only
  rw [sol_eq_tsum_largePositiveTerm ρ w l g hρ hw hg,sol_eq_tsum_largePositiveTerm ρ W l g hρ hW hg]
  change _ ≤ _ * (∑' j, U j q) ∧ _ ≤ _ + _ * (_ * ∑' j, V j q)
  change _ ≤ _ * (∑' j, U j q) ∧ _ * (∑' j, U j q) ≤ _ + _ * (_ * ∑' j, V j q)
  rw [tsum_eq_zero_add' (f := fun j => U j q) CompleteLattice.summable, mul_add,show U 0 q = _ from largePositiveTerm_zero ρ w l m n g cs q]
  constructor
  · exact le_self_add
  · refine add_le_add le_rfl ?_
    calc
      _ ≤ e * (∑' j, V j q) := (mul_le_of_le_one_left' d0).trans hpos
      _ = _ := by simp only [mul_assoc,← mul_assoc (ENNReal.ofReal (Real.exp (C*(q.1-l)))) _ _,heC,one_mul]
end StablePAM
