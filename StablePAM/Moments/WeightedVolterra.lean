import StablePAM.Moments.HeatMomentConvolution

/-! A uniform stability estimate for the Volterra inequality of two cutoffs. -/
open MeasureTheory ENNReal Set Filter
open scoped Topology
namespace StablePAM

/-- If the homogeneous Volterra operator contracts an envelope by one half,
an inhomogeneous input bounded by b times that envelope costs at most 2b.
An arbitrary finite preliminary bound is enough to start the iteration. -/
theorem le_of_weighted_iteration {X : Type*} {S : Set X} (D W : X → ℝ≥0∞)
    {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (h0 : ∀ x ∈ S, D x ≤ ENNReal.ofReal B * W x)
    (hs : ∀ k : ℝ, 0 ≤ k → (∀ x ∈ S, D x ≤ ENNReal.ofReal k * W x) →
      ∀ x ∈ S, D x ≤ ENNReal.ofReal (b + k/2) * W x)
    (x : X) (hx : x ∈ S) (hf : W x ≠ ∞) :
    D x ≤ ENNReal.ofReal (2*b) * W x := by
  let k := fun n : ℕ => 2*b+B*(1/2:ℝ)^n
  have hk (n : ℕ) : ∀ x ∈ S, D x ≤ ENNReal.ofReal (k n) * W x := by
    induction n with
    | zero =>
      intro x hx
      apply (h0 x hx).trans
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      dsimp [k]
      linarith
    | succ n ih =>
      intro x hx
      have he : k (n+1) = b + k n/2 := by dsimp [k]; rw [pow_succ]; ring
      rw [he]
      exact hs _ (by dsimp [k]; positivity) ih x hx
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hl : Tendsto k atTop (𝓝 (2*b)) := by
    simpa only [k,mul_zero,add_zero] using (ht.const_mul B).const_add (2*b)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hl) (Or.inr hf)) fun n => hk n x hx

end StablePAM
