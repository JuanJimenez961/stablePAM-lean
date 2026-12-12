import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Moments.Basic

/-! The von Bahr–Esseen inequality (Appendix A.4), with constant two. -/

open MeasureTheory ProbabilityTheory Set

namespace StablePAM

private noncomputable def signedPow (r x : ℝ) : ℝ := if 0 ≤ x then |x| ^ r else -|x| ^ r

private theorem signedPow_sub_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x y : ℝ) :
    |signedPow r x - signedPow r y| ≤ 2 * |x - y| ^ r := by
  wlog hxy : x ≤ y generalizing x y
  · simpa [abs_sub_comm] using this y x (le_of_not_ge hxy)
  have hd := sub_nonneg.mpr hxy
  rw [abs_sub_comm x y, abs_of_nonneg hd]
  by_cases hx : 0 ≤ x
  · have hy := hx.trans hxy
    simp only [signedPow, ite_eq_left hx, ite_eq_left hy, abs_of_nonneg hx, abs_of_nonneg hy]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy hr.le))]
    have h := Real.rpow_add_le_add_rpow hx hd hr.le hr1
    rw [add_sub_cancel] at h
    linarith [Real.rpow_nonneg hd r]
  by_cases hy : 0 ≤ y
  · simp only [signedPow, ite_eq_right hx, ite_eq_left hy, abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hy]
    have h₁ := Real.rpow_le_rpow (by linarith : 0 ≤ -x) (by linarith : -x ≤ y-x) hr.le
    have h₂ := Real.rpow_le_rpow hy (by linarith : y ≤ y-x) hr.le
    rw [abs_of_nonpos (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ -x) r, Real.rpow_nonneg hy r])]
    linarith
  · simp only [signedPow, ite_eq_right hx, ite_eq_right hy, abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)]
    have h₁ : (-y)^r ≤ (-x)^r := Real.rpow_le_rpow (by linarith) (by linarith) hr.le
    rw [abs_of_nonpos (by linarith)]
    have h := Real.rpow_add_le_add_rpow (by linarith : 0 ≤ -y) hd hr.le hr1
    rw [show -y + (y-x) = -x by ring] at h
    linarith [Real.rpow_nonneg hd r]

private theorem hasDerivAt_abs_pow_signed {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ q) (q * signedPow (q-1) x) x := by
  convert hasDerivAt_abs_rpow x hq using 1
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp only [signedPow, ite_eq_right (not_le.mpr h)]
    rw [show q-1 = (q-2)+1 by ring, Real.rpow_add_one (abs_ne_zero.mpr h.ne)]
    rw [abs_of_neg h]
    ring
  · simp [signedPow, Real.zero_rpow (by linarith : q-1 ≠ 0)]
  · simp only [signedPow, ite_eq_left h.le, abs_of_pos h]
    rw [show q-1 = (q-2)+1 by ring, Real.rpow_add_one h.ne']
    ring

/-- A one-step Taylor inequality for the real absolute moment. -/
private theorem abs_pow_step {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2) (x y : ℝ) :
    |x+y|^q ≤ |x|^q + q * signedPow (q-1) x * y + 2 * |y|^q := by
  let F (s : ℝ) := |x + s*y|^q - s * (q*signedPow (q-1) x*y) - (2*|y|^q)*s^q
  let F' (s : ℝ) := q*signedPow (q-1) (x+s*y)*y - q*signedPow (q-1) x*y - (2*|y|^q)*(q*s^(q-1))
  have hc : Continuous F := by dsimp [F]; fun_prop (disch := positivity)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt F (F' s) s := by
    have h₁ := (hasDerivAt_abs_pow_signed hq (x+s*y)).comp s ((hasDerivAt_id s).mul_const y |>.const_add x)
    have h₂ := (hasDerivAt_id s).mul_const (q*signedPow (q-1) x*y)
    have h₃ := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hs.1.ne')).const_mul (2*|y|^q)
    convert (h₁.sub h₂).sub h₃ using 1 <;> simp [F,F',Function.comp_def]; rfl
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F F' (by norm_num : (0:ℝ)<1) hc.continuousOn hD
  have h := signedPow_sub_le (by linarith : 0 < q-1) (by linarith : q-1 ≤ 1) (x+s*y) x
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hs.1,Real.mul_rpow hs.1.le (abs_nonneg y)] at h
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ q)) (abs_nonneg y)
  have hy : |y|^(q-1)*|y| = |y|^q := by
    by_cases h0 : y=0
    · simp [h0,Real.zero_rpow (by linarith : q ≠ 0)]
    rw [← Real.rpow_add_one (abs_ne_zero.mpr h0), sub_add_cancel]
  have hle : F' s ≤ 0 := by
    dsimp [F']; have hab := le_abs_self ((signedPow (q-1) (x+s*y) - signedPow (q-1) x)*y)
    rw [abs_mul] at hab
    calc
      _ = q*((signedPow (q-1) (x+s*y) - signedPow (q-1) x)*y) - (2*|y|^q)*(q*s^(q-1)) := by ring
      _ ≤ q*(|signedPow (q-1) (x+s*y) - signedPow (q-1) x| * |y|) - (2*|y|^q)*(q*s^(q-1)) := sub_le_sub_right (mul_le_mul_of_nonneg_left hab (by linarith)) _
      _ ≤ (q*(2*(s^(q-1)*|y|^(q-1)))*|y|) - (2*|y|^q)*(q*s^(q-1)) := by linarith only [hmul, mul_assoc q |signedPow (q-1) (x+s*y) - signedPow (q-1) x| |y|]
      _ = 0 := by rw [← hy]; ring
  rw [he] at hle
  simp [F, Real.zero_rpow (by linarith : q ≠ 0)] at hle
  linarith

/-- Appendix A.4. Any finite sum of independent centered real random variables has a
`q`-moment bounded by twice the sum of their `q`-moments for `1 < q ≤ 2`. -/
theorem vonBahrEsseen_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : iIndepFun Y P)
    (hm : ∀ i, Measurable (Y i)) {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2)
    (hL : ∀ i, MemLp (Y i) (ENNReal.ofReal q) P) (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (s : Finset ι) :
    (∫ ω, |∑ i ∈ s, Y i ω|^q ∂P) ≤ 2 * ∑ i ∈ s, ∫ ω, |Y i ω|^q ∂P := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have powInt {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal q) P) :
      Integrable (fun ω => |X ω|^q) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0] using hX.integrable_norm_rpow'
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | insert i s hi ih =>
    let X (ω : Ω) := ∑ j ∈ s, Y j ω
    let D (x : ℝ) := q * signedPow (q-1) x
    have hX : MemLp X (ENNReal.ofReal q) P := memLp_finsetSum s fun j _ => hL j
    have hXm : Measurable X := Finset.measurable_fun_sum _ fun j _ => hm j
    have hDm : Measurable D := by
      apply measurable_const.mul
      exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)
    have hDX : Integrable (fun ω => D (X ω)) P := by
      have hI := integrable_norm_rpow_of_le (f := X) hXm.aestronglyMeasurable (by linarith : 0 ≤ q-1) hq0 (by linarith : q-1 ≤ q) (by simpa [Real.norm_eq_abs] using powInt hX)
      refine (hI.const_mul q).mono' (hDm.comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      simp [D,signedPow,Real.norm_eq_abs,abs_mul,abs_of_nonneg hq0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (q-1)), apply_ite abs]
    have hiX : X ⟂ᵢ[P] Y i := by
      rw [show X = ∑ j ∈ s, Y j by ext ω; simp [X, Finset.sum_apply]]
      exact hY.indepFun_finsetSum_of_notMem hm hi
    have hdi : (fun ω => D (X ω)) ⟂ᵢ[P] Y i := hiX.comp hDm measurable_id
    have hiL : Integrable (Y i) P := (hL i).integrable (by simpa using hq.le)
    have hprod : Integrable (fun ω => D (X ω) * Y i ω) P := hdi.integrable_mul hDX hiL
    have hz := hdi.integral_fun_mul_eq_mul_integral hDX.1 hiL.1
    rw [hzero i, mul_zero] at hz
    simp only [Finset.sum_insert hi]
    calc
      (∫ ω, |Y i ω + X ω|^q ∂P) ≤ ∫ ω, |X ω|^q + D (X ω)*Y i ω + 2 * |Y i ω|^q ∂P := by
        apply integral_mono (powInt ((hL i).add hX)) (((powInt hX).add hprod).add ((powInt (hL i)).const_mul 2))
        intro ω
        simpa [D, add_comm (Y i ω) (X ω)] using abs_pow_step hq hq2 (X ω) (Y i ω)
      _ = (∫ ω, |X ω|^q ∂P) + 2 * ∫ ω, |Y i ω|^q ∂P := by
        have hsum : Integrable (fun ω => |X ω|^q + D (X ω)*Y i ω) P := (powInt hX).add hprod
        rw [integral_add hsum ((powInt (hL i)).const_mul 2), integral_add (powInt hX) hprod, hz, add_zero, integral_const_mul]
      _ ≤ _ := by dsimp [X]; linarith

end StablePAM
