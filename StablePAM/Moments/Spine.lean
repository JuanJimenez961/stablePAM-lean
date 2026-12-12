/-
Moments of order `1 + θ`, `0 < θ < 1`, of the cut-off solution (abstract form).

Notation of `Cutoff.lean`: transition densities `ρ`, weight `w` of the marks, starting time `t₀`,
initial profile `g ≤ 1`, and `sol c m (r,x) = e^{-c (r - t₀)} ∑_n chain_n(r,x)`.

Main result, `lintegral_sol_rpow_le`: let `N` satisfy the Mecke equation with intensity
`ds lam(dy) ν(dz)`, `∫ w dν = c`, `κ = ∫ w^{1+θ} dν`, and `ρ_t(x,y)^θ ≤ Dθ(t)`.  If
`1 + κ ∫_{t₀}^t Dθ(t - r) b(r) dr ≤ b(t)` for all `t ≥ t₀`, then

    E[sol(t,x)^{1+θ}] ≤ b(t).

Proof.  Write `E[sol^{1+θ}] = E[sol · sol^θ]`, expand the first factor over its chains and apply
the Mecke equation at the last atom `p` of the chain.  Adding the atom `p = (s,y,z)` gives
`sol_{N+δ_p}(q) ≤ sol_N(q) + w(z) sol_N(s,y) Z_N(s,y;q)` (`sol_add_dirac_le`), where `Z_N` is the
solution started at `(s,y)`.  Then `(a+b)^θ ≤ a^θ + b^θ`, and
`E[G Z_N(s,y;q)^θ] ≤ E[G] ρ(s,y;q)^θ` for every `G` that does not depend on the atoms after time
`s` (Hölder and `lintegral_mul_sol`).  The induction is `lintegral_solN_mul_sol_rpow_le`.
-/
import StablePAM.Solution.Cutoff
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {X : Type*} [MeasurableSpace X]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Inequalities and one-dimensional integrals -/

/-- Hölder's inequality in the form `E[G H^θ] ≤ E[G H]^θ E[G]^{1-θ}`. -/
lemma lintegral_mul_rpow_le {μ : Measure Ω} {G H : Ω → ℝ≥0∞} (hG : Measurable G)
    (hH : Measurable H) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∫⁻ ω, G ω * H ω ^ θ ∂μ ≤ (∫⁻ ω, G ω * H ω ∂μ) ^ θ * (∫⁻ ω, G ω ∂μ) ^ (1 - θ) := by
  have h1' : 0 < 1 - θ := by linarith
  have hpq : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ h0]; linarith, ?_⟩
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun ω => (G ω * H ω) ^ θ) (g := fun ω => G ω ^ (1 - θ))
    ((hG.mul hH).pow_const θ).aemeasurable (hG.pow_const (1 - θ)).aemeasurable
  have e1 : ∀ ω, ((fun ω => (G ω * H ω) ^ θ) * fun ω => G ω ^ (1 - θ)) ω = G ω * H ω ^ θ := by
    intro ω
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_right_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ h0.le h1'.le, show θ + (1 - θ) = 1 by ring,
      ENNReal.rpow_one]
  have e2 : ∀ ω, ((G ω * H ω) ^ θ) ^ (1 / θ) = G ω * H ω := by
    intro ω
    rw [← ENNReal.rpow_mul, mul_one_div_cancel h0.ne', ENNReal.rpow_one]
  have e3 : ∀ ω, (G ω ^ (1 - θ)) ^ (1 / (1 - θ)) = G ω := by
    intro ω
    rw [← ENNReal.rpow_mul, mul_one_div_cancel h1'.ne', ENNReal.rpow_one]
  simp_rw [e1, e2, e3, one_div_one_div] at key
  exact key

/-- Jensen's inequality for `x ↦ x^θ`, `0 < θ < 1`. -/
lemma lintegral_rpow_le_rpow_lintegral {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Ω → ℝ≥0∞}
    (hH : Measurable H) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∫⁻ ω, H ω ^ θ ∂μ ≤ (∫⁻ ω, H ω ∂μ) ^ θ := by
  have h := lintegral_mul_rpow_le (μ := μ) (G := fun _ => 1) measurable_const hH h0 h1
  simpa using h

/-- `c ∫_a^T e^{-c(T-s)} ds = 1 - e^{-c(T-a)}`, as a lower integral. -/
lemma lintegral_Ioo_exp_sub {c : ℝ} (hc : 0 ≤ c) {a T : ℝ} (haT : a ≤ T) :
    ENNReal.ofReal c * ∫⁻ s in Ioo a T, ENNReal.ofReal (Real.exp (-(c * (T - s))))
      = ENNReal.ofReal (1 - Real.exp (-(c * (T - a)))) := by
  have hcont : Continuous fun s : ℝ => Real.exp (-(c * (T - s))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont.intervalIntegrable a T).1.mono_set Ioo_subset_Ioc_self)
      (ae_of_all _ fun s => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul hc, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le haT]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ uIcc a T, HasDerivAt (fun s : ℝ => Real.exp (-(c * (T - s))))
      (c * Real.exp (-(c * (T - s)))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(c * (T - s))) c s := by
      have h := (((hasDerivAt_id s).const_sub T).const_mul c).neg
      simp only [mul_neg, mul_one, neg_neg] at h
      exact h
    have h2 := h1.exp
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ => c * Real.exp (-(c * (T - s)))).intervalIntegrable
      a T)]
  simp

/-- Tonelli on the triangle `t₀ < r < s < T`. -/
lemma lintegral_Ioo_mul_lintegral_Ioo (t₀ : ℝ) {E φ : ℝ → ℝ≥0∞} (hE : Measurable E)
    (hφ : Measurable φ) (T : ℝ) :
    ∫⁻ s in Ioo t₀ T, E s * ∫⁻ r in Ioo t₀ s, φ r
      = ∫⁻ r in Ioo t₀ T, (∫⁻ s in Ioo r T, E s) * φ r := by
  have hF : Measurable fun z : ℝ × ℝ => E z.1 * (Iio z.1).indicator φ z.2 := by
    have : (fun z : ℝ × ℝ => (Iio z.1).indicator φ z.2)
        = {z : ℝ × ℝ | z.2 < z.1}.indicator fun z => φ z.2 := by
      funext z
      by_cases h : z.2 < z.1
      · rw [indicator_of_mem (show z.2 ∈ Iio z.1 from h),
          indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.2 < z.1} from h)]
      · rw [indicator_of_notMem (show z.2 ∉ Iio z.1 from h),
          indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z.2 < z.1} from h)]
    have h2 : Measurable fun z : ℝ × ℝ => (Iio z.1).indicator φ z.2 := by
      rw [this]
      exact (hφ.comp measurable_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
    exact (hE.comp measurable_fst).mul h2
  have h1 : ∫⁻ s in Ioo t₀ T, E s * ∫⁻ r in Ioo t₀ s, φ r
      = ∫⁻ s in Ioo t₀ T, ∫⁻ r in Ioo t₀ T, E s * (Iio s).indicator φ r := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hset : Iio s ∩ Ioo t₀ T = Ioo t₀ s := by
      ext r
      constructor
      · rintro ⟨h1, h2, _⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, h2.trans hs.2⟩
    rw [lintegral_const_mul _ (hφ.indicator measurableSet_Iio),
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset]
  have h2 : ∫⁻ s in Ioo t₀ T, ∫⁻ r in Ioo t₀ T, E s * (Iio s).indicator φ r
      = ∫⁻ r in Ioo t₀ T, ∫⁻ s in Ioo t₀ T, E s * (Iio s).indicator φ r :=
    lintegral_lintegral_swap hF.aemeasurable
  have h3 : ∫⁻ r in Ioo t₀ T, ∫⁻ s in Ioo t₀ T, E s * (Iio s).indicator φ r
      = ∫⁻ r in Ioo t₀ T, (∫⁻ s in Ioo r T, E s) * φ r := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have e : ∀ s, E s * (Iio s).indicator φ r = (Ioi r).indicator (fun s => E s * φ r) s := by
      intro s
      by_cases h : r < s
      · rw [indicator_of_mem (show r ∈ Iio s from h), indicator_of_mem (show s ∈ Ioi r from h)]
      · rw [indicator_of_notMem (show r ∉ Iio s from h),
          indicator_of_notMem (show s ∉ Ioi r from h), mul_zero]
    have hset : Ioi r ∩ Ioo t₀ T = Ioo r T := by
      ext s
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hr.1.trans h1, h2⟩
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hset,
      lintegral_mul_const _ hE]
  rw [h1, h2, h3]

/-- `c ∫_{t₀}^T e^{-c(T-s)} ∫_{t₀}^s φ(r) dr ds + ∫_{t₀}^T e^{-c(T-s)} φ(s) ds = ∫_{t₀}^T φ`. -/
lemma lintegral_Ioo_exp_mul_lintegral_Ioo (t₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) (T : ℝ) :
    ENNReal.ofReal c * (∫⁻ s in Ioo t₀ T, ENNReal.ofReal (Real.exp (-(c * (T - s))))
          * ∫⁻ r in Ioo t₀ s, φ r)
        + ∫⁻ s in Ioo t₀ T, ENNReal.ofReal (Real.exp (-(c * (T - s)))) * φ s
      = ∫⁻ r in Ioo t₀ T, φ r := by
  have hE : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * (T - s)))) := by fun_prop
  have hEφ : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * (T - s)))) * φ s :=
    hE.mul hφ
  rw [lintegral_Ioo_mul_lintegral_Ioo t₀ hE hφ T, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ hEφ]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hx : Real.exp (-(c * (T - r))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr hr.2.le)))
  rw [← mul_assoc, lintegral_Ioo_exp_sub hc hr.2.le, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hx) (Real.exp_pos _).le]
  simp

variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)

/-! ### Adding one atom -/

/-- The profile `q ↦ ρ_{q.1 - s}(q.2, y)` of the solution started from the point `(s, y)`. -/
def kprof (s : ℝ) (y : X) : ℝ × X → ℝ≥0∞ := fun q => ρ (q.1 - s) q.2 y

lemma measurable_kprof (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (s : ℝ) (y : X) :
    Measurable (kprof ρ s y) :=
  hρ.comp (by fun_prop : Measurable fun q : ℝ × X => (q.1 - s, q.2, y))

/-- `∑_n chain_n(q) = g(q) + ∫ link(q,p) ∑_n chain_n(p) m(dp)`. -/
lemma tsum_chain_eq (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) :
    ∑' n, chain ρ w t₀ g m n q
      = g q + ∫⁻ p, link ρ w t₀ q p * ∑' n, chain ρ w t₀ g m n (p.1, p.2.1) ∂m := by
  have hm : ∀ n, Measurable fun p : Atom X =>
      link ρ w t₀ q p * chain ρ w t₀ g m n (p.1, p.2.1) := fun n =>
    ((measurable_link ρ w t₀ hρ hw).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_chain ρ w t₀ g hρ hw hg m n).comp
        (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  rfl

lemma sum_range_chain_succ (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m : Measure (Atom X)) [SFinite m] (n : ℕ)
    (q : ℝ × X) :
    ∑ k ∈ Finset.range (n + 1), chain ρ w t₀ g m k q
      = g q + ∫⁻ p, link ρ w t₀ q p
          * ∑ k ∈ Finset.range n, chain ρ w t₀ g m k (p.1, p.2.1) ∂m := by
  have hm : ∀ n, Measurable fun p : Atom X =>
      link ρ w t₀ q p * chain ρ w t₀ g m n (p.1, p.2.1) := fun n =>
    ((measurable_link ρ w t₀ hρ hw).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_chain ρ w t₀ g hρ hw hg m n).comp
        (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
  rw [Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range n, _) _]
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun k _ => hm k]
  rfl

/-- Adding the atom `p = (s,y,z)`, `s > t₀`, increases `∑_n chain_n(q)` by at most
`1_{s < q.1} w(z) ∑_n chain_n(s,y) ∑_n chain^{(s,y)}_n(q)`. -/
lemma tsum_chain_add_dirac_le [MeasurableSingletonClass X]
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (m : Measure (Atom X)) [SFinite m] (p : Atom X) (hp : t₀ < p.1)
    (q : ℝ × X) :
    ∑' n, chain ρ w t₀ g (m + Measure.dirac p) n q
      ≤ ∑' n, chain ρ w t₀ g m n q
        + if p.1 < q.1 then w p.2.2 * (∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
            * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q else 0 := by
  have hgK : Measurable (kprof ρ p.1 p.2.1) := measurable_kprof ρ hρ p.1 p.2.1
  have hSm : Measurable fun q : ℝ × X => ∑' n, chain ρ w t₀ g m n q :=
    Measurable.tsum fun n => measurable_chain ρ w t₀ g hρ hw hg m n
  have hSKm : Measurable fun q : ℝ × X => ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q :=
    Measurable.tsum fun n => measurable_chain ρ w p.1 _ hρ hw hgK m n
  have hproj : Measurable fun p' : Atom X => (p'.1, p'.2.1) := by fun_prop
  have key : ∀ q : ℝ × X, g q + ∫⁻ p', link ρ w t₀ q p'
        * ((∑' n, chain ρ w t₀ g m n (p'.1, p'.2.1))
          + if p.1 < p'.1 then w p.2.2 * (∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
            * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n (p'.1, p'.2.1) else 0)
        ∂(m + Measure.dirac p)
      ≤ ∑' n, chain ρ w t₀ g m n q
        + if p.1 < q.1 then w p.2.2 * (∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
            * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q else 0 := by
    intro q
    have hlink : Measurable fun p' : Atom X => link ρ w t₀ q p' :=
      (measurable_link ρ w t₀ hρ hw).comp (measurable_const.prodMk measurable_id)
    have hlinkK : Measurable fun p' : Atom X => link ρ w p.1 q p' :=
      (measurable_link ρ w p.1 hρ hw).comp (measurable_const.prodMk measurable_id)
    have e : ∀ p' : Atom X, link ρ w t₀ q p'
          * ((∑' n, chain ρ w t₀ g m n (p'.1, p'.2.1))
            + if p.1 < p'.1 then w p.2.2 * (∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
              * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n (p'.1, p'.2.1) else 0)
        = link ρ w t₀ q p' * (∑' n, chain ρ w t₀ g m n (p'.1, p'.2.1))
          + w p.2.2 * (∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
            * (link ρ w p.1 q p'
              * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n (p'.1, p'.2.1)) := by
      intro p'
      unfold link
      by_cases h1 : t₀ < p'.1 ∧ p'.1 < q.1
      · by_cases h2 : p.1 < p'.1
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (⟨h2, h1.2⟩ : p.1 < p'.1 ∧ p'.1 < q.1)]
          ring
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h : p.1 < p'.1 ∧ p'.1 < q.1 => h2 h.1)]
          ring
      · have h3 : ¬(p.1 < p'.1 ∧ p'.1 < q.1) := fun h => h1 ⟨hp.trans h.1, h.2⟩
        rw [ite_eq_right h1, ite_eq_right h3]
        simp
    have hA : Measurable fun p' : Atom X =>
        link ρ w t₀ q p' * ∑' n, chain ρ w t₀ g m n (p'.1, p'.2.1) :=
      hlink.mul (hSm.comp hproj)
    have hB : Measurable fun p' : Atom X => link ρ w p.1 q p'
        * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n (p'.1, p'.2.1) :=
      hlinkK.mul (hSKm.comp hproj)
    simp_rw [e]
    have hlk0 : link ρ w p.1 q p = 0 := ite_eq_right fun h => lt_irrefl _ h.1
    rw [lintegral_add_measure, lintegral_dirac, lintegral_add_left hA,
      lintegral_const_mul _ hB, hlk0, zero_mul, mul_zero, add_zero]
    have hS' := tsum_chain_eq ρ w t₀ g hρ hw hg m q
    have hSK' := tsum_chain_eq ρ w p.1 (kprof ρ p.1 p.2.1) hρ hw hgK m q
    by_cases hpq : p.1 < q.1
    · have hl : link ρ w t₀ q p = w p.2.2 * kprof ρ p.1 p.2.1 q := ite_eq_left ⟨hp, hpq⟩
      rw [ite_eq_left hpq, hl, hS', hSK']
      apply le_of_eq
      ring
    · have hl : link ρ w t₀ q p = 0 := ite_eq_right fun h => hpq h.2
      have hz : ∀ p' : Atom X, link ρ w p.1 q p' = 0 := fun p' =>
        ite_eq_right fun h => hpq (h.1.trans h.2)
      rw [ite_eq_right hpq, hl, hS']
      simp [hz]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_chain_succ ρ w t₀ g hρ hw hg (m + Measure.dirac p) n q]
    exact le_trans (add_le_add le_rfl (lintegral_mono fun p' => mul_le_mul' le_rfl (ih _)))
      (key q)

/-- Adding the atom `p = (s,y,z)`, `t₀ < s < q.1`:
`sol_{m+δ_p}(q) ≤ sol_m(q) + w(z) sol_m(s,y) Z_m(s,y;q)`. -/
lemma sol_add_dirac_le [MeasurableSingletonClass X]
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (c : ℝ) (m : Measure (Atom X)) [SFinite m] (p : Atom X) (hp : t₀ < p.1)
    (q : ℝ × X) (hpq : p.1 < q.1) :
    sol ρ w t₀ g c (m + Measure.dirac p) q ≤ sol ρ w t₀ g c m q
      + w p.2.2 * sol ρ w t₀ g c m (p.1, p.2.1) * sol ρ w p.1 (kprof ρ p.1 p.2.1) c m q := by
  have h := tsum_chain_add_dirac_le ρ w t₀ g hρ hw hg m p hp q
  rw [ite_eq_left hpq] at h
  have he : ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀))))
      = ENNReal.ofReal (Real.exp (-(c * (p.1 - t₀))))
        * ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  calc sol ρ w t₀ g c (m + Measure.dirac p) q
      ≤ ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * (∑' n, chain ρ w t₀ g m n q
          + w p.2.2 * (∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
            * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q) := mul_le_mul' le_rfl h
    _ = ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * (∑' n, chain ρ w t₀ g m n q)
          + w p.2.2 * (ENNReal.ofReal (Real.exp (-(c * (p.1 - t₀))))
              * ∑' n, chain ρ w t₀ g m n (p.1, p.2.1))
            * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q) := by
        rw [mul_add]
        congr 1
        rw [he]
        ring
    _ = _ := rfl

/-- An atom at a time `≥ q.1` does not change the solution at `q`. -/
lemma sol_add_dirac [MeasurableSingletonClass X] (c : ℝ) (m : Measure (Atom X)) (p₀ : Atom X)
    (q : ℝ × X) (h : q.1 ≤ p₀.1) :
    sol ρ w t₀ g c (m + Measure.dirac p₀) q = sol ρ w t₀ g c m q := by
  simp only [sol, chain_add_dirac ρ w t₀ g m p₀ _ q h]

/-- The solution with the chains of at most `n - 1` atoms. -/
noncomputable def solN (c : ℝ) (n : ℕ) (m : Measure (Atom X)) (q : ℝ × X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * ∑ k ∈ Finset.range n, chain ρ w t₀ g m k q

lemma solN_add_dirac [MeasurableSingletonClass X] (c : ℝ) (n : ℕ) (m : Measure (Atom X))
    (p₀ : Atom X) (q : ℝ × X) (h : q.1 ≤ p₀.1) :
    solN ρ w t₀ g c n (m + Measure.dirac p₀) q = solN ρ w t₀ g c n m q := by
  simp only [solN, chain_add_dirac ρ w t₀ g m p₀ _ q h]

lemma measurable_solN_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N]
    (n : ℕ) : Measurable fun u : (ℝ × X) × Ω => solN ρ w t₀ g c n (N u.2) u.1 := by
  unfold solN
  exact (by fun_prop : Measurable fun u : (ℝ × X) × Ω =>
      ENNReal.ofReal (Real.exp (-(c * (u.1.1 - t₀))))).mul
    (Finset.measurable_sum _ fun k _ => measurable_chain_kernel ρ w t₀ g hρ hw hg N k)

/-- Decomposition of `solN` at the last atom of the chain. -/
lemma solN_succ (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (c : ℝ) (m : Measure (Atom X)) [SFinite m] (n : ℕ) (q : ℝ × X) :
    solN ρ w t₀ g c (n + 1) m q = ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * g q
      + ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
          * solN ρ w t₀ g c n m (p.1, p.2.1)) ∂m := by
  have hm : Measurable fun p : Atom X =>
      link ρ w t₀ q p * ∑ k ∈ Finset.range n, chain ρ w t₀ g m k (p.1, p.2.1) :=
    ((measurable_link ρ w t₀ hρ hw).comp (measurable_const.prodMk measurable_id)).mul
      (Finset.measurable_sum _ fun k _ => (measurable_chain ρ w t₀ g hρ hw hg m k).comp
        (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
  unfold solN
  rw [sum_range_chain_succ ρ w t₀ g hρ hw hg m n q, mul_add, ← lintegral_const_mul _ hm]
  congr 1
  refine lintegral_congr fun p => ?_
  have he : ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀))))
      = ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
        * ENNReal.ofReal (Real.exp (-(c * (p.1 - t₀)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  ring

variable {lam : Measure X} {ν : Measure ℝ}

/-! ### Means against a weight that does not depend on the atoms after time `t₀` -/

lemma isHarmonic_kprof (hρ : IsTransitionDensity ρ lam) (s : ℝ) (y : X) :
    IsHarmonic ρ lam s (kprof ρ s y) where
  measurable := measurable_kprof ρ hρ.measurable s y
  lintegral_eq := by
    intro s' r x hs hr
    have h := hρ.chapman_kolmogorov (r - s') (s' - s) x y (sub_pos.mpr hr) (sub_pos.mpr hs)
    rw [show r - s' + (s' - s) = r - s by ring] at h
    exact h

lemma isHarmonic_const_one (hρ : IsTransitionDensity ρ lam) :
    IsHarmonic ρ lam t₀ (fun _ => 1) where
  measurable := measurable_const
  lintegral_eq := by
    intro s r x _ hr
    simp only [mul_one]
    exact hρ.lintegral_eq_one (r - s) x (sub_pos.mpr hr)

/-- `E[H chain_n(r,x)] = E[H] (∫ w dν)^n (r - t₀)^n / n! · g(r,x)` if `H` does not depend on the
atoms after time `t₀`. -/
theorem lintegral_mul_chain [SFinite lam] [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (H : Measure (Atom X) → ℝ≥0∞) (hH : Measurable fun ω => H (N ω))
    (hinv : ∀ ω p, t₀ < p.1 → H (N ω + Measure.dirac p) = H (N ω)) (n : ℕ) (q : ℝ × X) :
    ∫⁻ ω, H (N ω) * chain ρ w t₀ g (N ω) n q ∂P
      = (∫⁻ ω, H (N ω) ∂P) * ((∫⁻ z, w z ∂ν) ^ n
          * ENNReal.ofReal (max (q.1 - t₀) 0 ^ n / n.factorial) * g q) := by
  induction n generalizing q with
  | zero =>
    simp only [chain, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one,
      one_mul]
    rw [lintegral_mul_const _ hH]
  | succ n ih =>
    have hch : Measurable fun u : Atom X × Ω => chain ρ w t₀ g (N u.2) n (u.1.1, u.1.2.1) :=
      (measurable_chain_kernel ρ w t₀ g hρ.measurable hw hg.measurable N n).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
    have hlk : Measurable fun u : Atom X × Ω => link ρ w t₀ q u.1 :=
      (measurable_link ρ w t₀ hρ.measurable hw).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => (q, u.1))
    have hF1 : Measurable fun u : Atom X × Ω =>
        H (N u.2) * (link ρ w t₀ q u.1 * chain ρ w t₀ g (N u.2) n (u.1.1, u.1.2.1)) :=
      (hH.comp measurable_snd).mul (hlk.mul hch)
    have hpt : ∀ (p : Atom X) (ω : Ω), H (N ω + Measure.dirac p)
          * (link ρ w t₀ q p * chain ρ w t₀ g (N ω + Measure.dirac p) n (p.1, p.2.1))
        = H (N ω) * (link ρ w t₀ q p * chain ρ w t₀ g (N ω) n (p.1, p.2.1)) := by
      intro p ω
      rw [chain_add_dirac ρ w t₀ g (N ω) p n (p.1, p.2.1) le_rfl]
      by_cases hp : t₀ < p.1 ∧ p.1 < q.1
      · rw [hinv ω p hp.1]
      · rw [show link ρ w t₀ q p = 0 from ite_eq_right hp]
        simp
    have hF2 : Measurable fun u : Atom X × Ω => H (N u.2 + Measure.dirac u.1)
        * (link ρ w t₀ q u.1
          * chain ρ w t₀ g (N u.2 + Measure.dirac u.1) n (u.1.1, u.1.2.1)) := by
      have : (fun u : Atom X × Ω => H (N u.2 + Measure.dirac u.1)
          * (link ρ w t₀ q u.1
            * chain ρ w t₀ g (N u.2 + Measure.dirac u.1) n (u.1.1, u.1.2.1)))
          = fun u => H (N u.2)
            * (link ρ w t₀ q u.1 * chain ρ w t₀ g (N u.2) n (u.1.1, u.1.2.1)) :=
        funext fun u => hpt u.1 u.2
      rw [this]
      exact hF1
    have h0 : ∫⁻ ω, H (N ω) * chain ρ w t₀ g (N ω) (n + 1) q ∂P
        = ∫⁻ ω, ∫⁻ p, H (N ω)
            * (link ρ w t₀ q p * chain ρ w t₀ g (N ω) n (p.1, p.2.1)) ∂(N ω) ∂P := by
      refine lintegral_congr fun ω => ?_
      have hmω : Measurable fun p : Atom X =>
          link ρ w t₀ q p * chain ρ w t₀ g (N ω) n (p.1, p.2.1) :=
        ((measurable_link ρ w t₀ hρ.measurable hw).comp
            (measurable_const.prodMk measurable_id)).mul
          ((measurable_chain ρ w t₀ g hρ.measurable hw hg.measurable (N ω) n).comp
            (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
      rw [lintegral_const_mul _ hmω]
      rfl
    rw [h0, hM.mecke (fun p m => H m * (link ρ w t₀ q p * chain ρ w t₀ g m n (p.1, p.2.1)))
      hF1 hF2]
    have h3 : ∀ p : Atom X, ∫⁻ ω, H (N ω + Measure.dirac p)
          * (link ρ w t₀ q p * chain ρ w t₀ g (N ω + Measure.dirac p) n (p.1, p.2.1)) ∂P
        = link ρ w t₀ q p * (((∫⁻ ω, H (N ω) ∂P) * ((∫⁻ z, w z ∂ν) ^ n
            * ENNReal.ofReal (max (p.1 - t₀) 0 ^ n / n.factorial))) * g (p.1, p.2.1)) := by
      intro p
      simp_rw [hpt p]
      have hω : Measurable fun ω : Ω => H (N ω) * chain ρ w t₀ g (N ω) n (p.1, p.2.1) :=
        hH.mul (hch.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω)))
      have e : ∀ ω, H (N ω) * (link ρ w t₀ q p * chain ρ w t₀ g (N ω) n (p.1, p.2.1))
          = link ρ w t₀ q p * (H (N ω) * chain ρ w t₀ g (N ω) n (p.1, p.2.1)) := fun ω => by
        ring
      simp_rw [e]
      rw [lintegral_const_mul _ hω, ih]
      ring
    simp_rw [h3]
    rw [lintegral_link_mul ρ w t₀ g hρ hw hg q
      (G := fun s => (∫⁻ ω, H (N ω) ∂P) * ((∫⁻ z, w z ∂ν) ^ n
        * ENNReal.ofReal (max (s - t₀) 0 ^ n / n.factorial)))
      (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_Ioo_pow, pow_succ]
    ring

/-- `e^{-cτ} ∑_n c^n τ^n / n! · A = A`. -/
lemma exp_mul_tsum_pow_mul {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) (A : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-(c * τ)))
        * ∑' n : ℕ, ENNReal.ofReal c ^ n * ENNReal.ofReal (τ ^ n / n.factorial) * A = A := by
  have hterm : ∀ n : ℕ, ENNReal.ofReal c ^ n * ENNReal.ofReal (τ ^ n / n.factorial) * A
      = ENNReal.ofReal ((c * τ) ^ n / n.factorial) * A := by
    intro n
    rw [← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (pow_nonneg hc n), mul_pow, mul_div_assoc]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← mul_assoc]
  have hsum : HasSum (fun n : ℕ => (c * τ) ^ n / n.factorial) (Real.exp (c * τ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * τ)
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (pow_nonneg (mul_nonneg hc hτ) n) (Nat.cast_nonneg _)) hsum.summable,
    hsum.tsum_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- `E[H sol(r,x)] = E[H] g(r,x)` if `H` does not depend on the atoms after time `t₀`. -/
theorem lintegral_mul_sol [SFinite lam] [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (H : Measure (Atom X) → ℝ≥0∞) (hH : Measurable fun ω => H (N ω))
    (hinv : ∀ ω p, t₀ < p.1 → H (N ω + Measure.dirac p) = H (N ω)) (q : ℝ × X)
    (hq : t₀ ≤ q.1) :
    ∫⁻ ω, H (N ω) * sol ρ w t₀ g c (N ω) q ∂P = (∫⁻ ω, H (N ω) ∂P) * g q := by
  have hmeas : ∀ n, Measurable fun ω : Ω => H (N ω) * chain ρ w t₀ g (N ω) n q := fun n =>
    hH.mul ((measurable_chain_kernel ρ w t₀ g hρ.measurable hw hg.measurable N n).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω)))
  have e : ∀ ω, H (N ω) * sol ρ w t₀ g c (N ω) q
      = ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀))))
        * ∑' n, H (N ω) * chain ρ w t₀ g (N ω) n q := by
    intro ω
    rw [ENNReal.tsum_mul_left]
    unfold sol
    ring
  simp_rw [e]
  rw [lintegral_const_mul _ (Measurable.tsum hmeas),
    lintegral_tsum fun n => (hmeas n).aemeasurable]
  simp_rw [lintegral_mul_chain ρ w t₀ g hM hρ hw hg H hH hinv, hC,
    max_eq_left (sub_nonneg.mpr hq)]
  have e2 : ∀ n : ℕ, (∫⁻ ω, H (N ω) ∂P) * (ENNReal.ofReal c ^ n
        * ENNReal.ofReal ((q.1 - t₀) ^ n / n.factorial) * g q)
      = ENNReal.ofReal c ^ n * ENNReal.ofReal ((q.1 - t₀) ^ n / n.factorial)
        * ((∫⁻ ω, H (N ω) ∂P) * g q) := fun n => by ring
  simp_rw [e2]
  exact exp_mul_tsum_pow_mul hc (sub_nonneg.mpr hq) _

/-! ### The moment bound -/

lemma measurable_lintegral_Ioo (t₀ : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun s : ℝ => ∫⁻ r in Ioo t₀ s, φ r := by
  have e : (fun s : ℝ => ∫⁻ r in Ioo t₀ s, φ r) = fun s => ∫⁻ r, (Ioo t₀ s).indicator φ r :=
    funext fun s => (lintegral_indicator measurableSet_Ioo φ).symm
  have hF : Measurable fun z : ℝ × ℝ => (Ioo t₀ z.1).indicator φ z.2 := by
    have : (fun z : ℝ × ℝ => (Ioo t₀ z.1).indicator φ z.2)
        = {z : ℝ × ℝ | t₀ < z.2 ∧ z.2 < z.1}.indicator fun z => φ z.2 := by
      funext z
      by_cases h : t₀ < z.2 ∧ z.2 < z.1
      · rw [indicator_of_mem (show z.2 ∈ Ioo t₀ z.1 from h),
          indicator_of_mem (show z ∈ {z : ℝ × ℝ | t₀ < z.2 ∧ z.2 < z.1} from h)]
      · rw [indicator_of_notMem (show z.2 ∉ Ioo t₀ z.1 from h),
          indicator_of_notMem (show z ∉ {z : ℝ × ℝ | t₀ < z.2 ∧ z.2 < z.1} from h)]
    rw [this]
    exact (hφ.comp measurable_snd).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  rw [e]
  exact hF.lintegral_prod_right'

section Moment

variable [SFinite lam] [SFinite ν] [MeasurableSingletonClass X] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]

omit [IsProbabilityMeasure P] in
/-- Adding the atom `p = (s,y,z)`, `t₀ < s < q.1`, and taking the mean:
`E[solN(s,y) sol_{N+δ_p}(q)^θ] ≤ E[solN(s,y) sol(q)^θ]
  + w(z)^θ ρ_{q.1-s}(q.2,y)^θ E[solN(s,y) sol(s,y)^θ]`. -/
lemma lintegral_solN_mul_sol_add_dirac_le
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (n : ℕ) (q : ℝ × X) (p : Atom X) (hp : t₀ < p.1) (hpq : p.1 < q.1) :
    ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
        * sol ρ w t₀ g c (N ω + Measure.dirac p) q ^ θ ∂P
      ≤ ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1) * sol ρ w t₀ g c (N ω) q ^ θ ∂P
        + w p.2.2 ^ θ * ρ (q.1 - p.1) q.2 p.2.1 ^ θ
          * ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
              * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ ∂P := by
  have hsN : Measurable fun ω : Ω => solN ρ w t₀ g c n (N ω) (p.1, p.2.1) := by
    have h := (measurable_solN_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N n).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((p.1, p.2.1), ω))
    exact h
  have hs : ∀ q : ℝ × X, Measurable fun ω : Ω => sol ρ w t₀ g c (N ω) q := fun q => by
    have h := (measurable_sol_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hK : IsHarmonic ρ lam p.1 (kprof ρ p.1 p.2.1) := isHarmonic_kprof ρ hρ p.1 p.2.1
  have hZ : Measurable fun ω : Ω => sol ρ w p.1 (kprof ρ p.1 p.2.1) c (N ω) q := by
    have h := (measurable_sol_kernel ρ w p.1 (kprof ρ p.1 p.2.1) hρ.measurable hw hK.measurable
      c N).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hG : Measurable fun ω : Ω => solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
      * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ := hsN.mul ((hs _).pow_const θ)
  have hpt : ∀ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
        * sol ρ w t₀ g c (N ω + Measure.dirac p) q ^ θ
      ≤ solN ρ w t₀ g c n (N ω) (p.1, p.2.1) * sol ρ w t₀ g c (N ω) q ^ θ
        + w p.2.2 ^ θ * (solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
            * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ
          * sol ρ w p.1 (kprof ρ p.1 p.2.1) c (N ω) q ^ θ) := by
    intro ω
    have h := sol_add_dirac_le ρ w t₀ g hρ.measurable hw hg.measurable c (N ω) p hp q hpq
    refine (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow h h0.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1.le))).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le]
    ring
  have hA : Measurable fun ω : Ω => solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
      * sol ρ w t₀ g c (N ω) q ^ θ := hsN.mul ((hs q).pow_const θ)
  have hB : Measurable fun ω : Ω => solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
      * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ
      * sol ρ w p.1 (kprof ρ p.1 p.2.1) c (N ω) q ^ θ := hG.mul (hZ.pow_const θ)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hA, lintegral_const_mul _ hB]
  refine add_le_add le_rfl ?_
  have hH := lintegral_mul_rpow_le (μ := P) hG hZ h0 h1
  have hmean : ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
        * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ
        * sol ρ w p.1 (kprof ρ p.1 p.2.1) c (N ω) q ∂P
      = (∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
          * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ ∂P) * kprof ρ p.1 p.2.1 q :=
    lintegral_mul_sol ρ w p.1 (kprof ρ p.1 p.2.1) hM hρ hw hK hc hC
      (fun m => solN ρ w t₀ g c n m (p.1, p.2.1) * sol ρ w t₀ g c m (p.1, p.2.1) ^ θ) hG
      (fun ω p' hp' => by
        rw [solN_add_dirac ρ w t₀ g c n (N ω) p' (p.1, p.2.1) hp'.le,
          sol_add_dirac ρ w t₀ g c (N ω) p' (p.1, p.2.1) hp'.le]) q hpq.le
  rw [hmean] at hH
  refine (mul_le_mul' le_rfl hH).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_right_comm (_ ^ θ) (_ ^ θ) (_ ^ (1 - θ)),
    ← ENNReal.rpow_add_of_nonneg _ _ h0.le (by linarith : (0 : ℝ) ≤ 1 - θ),
    show θ + (1 - θ) = 1 by ring, ENNReal.rpow_one]
  unfold kprof
  ring

omit [IsProbabilityMeasure P] in
/-- The Mecke equation at the last atom of the chains of `solN`. -/
lemma lintegral_solN_succ_mul_sol_rpow_le
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (n : ℕ) (q' q : ℝ × X) (hq : q'.1 ≤ q.1) :
    ∫⁻ ω, solN ρ w t₀ g c (n + 1) (N ω) q' * sol ρ w t₀ g c (N ω) q ^ θ ∂P
      ≤ ENNReal.ofReal (Real.exp (-(c * (q'.1 - t₀)))) * g q'
          * ∫⁻ ω, sol ρ w t₀ g c (N ω) q ^ θ ∂P
        + ∫⁻ p, link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
            * (∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1) * sol ρ w t₀ g c (N ω) q ^ θ ∂P
              + w p.2.2 ^ θ * ρ (q.1 - p.1) q.2 p.2.1 ^ θ
                * ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
                    * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ ∂P))
          ∂((volume : Measure ℝ).prod (lam.prod ν)) := by
  have hsol : Measurable fun ω : Ω => sol ρ w t₀ g c (N ω) q := by
    have h := (measurable_sol_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hΨ : Measurable fun ω : Ω => sol ρ w t₀ g c (N ω) q ^ θ := hsol.pow_const θ
  have hK' : ∀ u : Atom X × Ω,
      (N.comap Prod.snd measurable_snd + Kernel.deterministic Prod.fst measurable_fst :
        Kernel (Atom X × Ω) (Atom X)) u = N u.2 + Measure.dirac u.1 := fun u => by
    rw [add_apply, Kernel.comap_apply, Kernel.deterministic_apply]
  have hsolK' : Measurable fun u : Atom X × Ω =>
      sol ρ w t₀ g c (N u.2 + Measure.dirac u.1) q := by
    have h := (measurable_sol_kernel ρ w t₀ g hρ.measurable hw hg.measurable c
        (N.comap Prod.snd measurable_snd + Kernel.deterministic Prod.fst measurable_fst :
          Kernel (Atom X × Ω) (Atom X))).comp
      (measurable_const.prodMk measurable_id : Measurable fun u : Atom X × Ω => (q, u))
    simp only [hK'] at h
    exact h
  have hsolNK' : Measurable fun u : Atom X × Ω =>
      solN ρ w t₀ g c n (N u.2 + Measure.dirac u.1) (u.1.1, u.1.2.1) := by
    have h := (measurable_solN_kernel ρ w t₀ g hρ.measurable hw hg.measurable c
        (N.comap Prod.snd measurable_snd + Kernel.deterministic Prod.fst measurable_fst :
          Kernel (Atom X × Ω) (Atom X)) n).comp
      (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u))
    simp only [hK'] at h
    exact h
  have hsolN : Measurable fun u : Atom X × Ω =>
      solN ρ w t₀ g c n (N u.2) (u.1.1, u.1.2.1) := by
    have h := (measurable_solN_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N n).comp
      (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
    exact h
  have hlk : Measurable fun u : Atom X × Ω => link ρ w t₀ q' u.1 :=
    (measurable_link ρ w t₀ hρ.measurable hw).comp
      (by fun_prop : Measurable fun u : Atom X × Ω => (q', u.1))
  have hE : Measurable fun u : Atom X × Ω =>
      ENNReal.ofReal (Real.exp (-(c * (q'.1 - u.1.1)))) := by fun_prop
  have hF1 : Measurable fun u : Atom X × Ω =>
      link ρ w t₀ q' u.1 * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - u.1.1))))
        * solN ρ w t₀ g c n (N u.2) (u.1.1, u.1.2.1)) * sol ρ w t₀ g c (N u.2) q ^ θ :=
    (hlk.mul (hE.mul hsolN)).mul ((hsol.comp measurable_snd).pow_const θ)
  have hF2 : Measurable fun u : Atom X × Ω =>
      link ρ w t₀ q' u.1 * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - u.1.1))))
        * solN ρ w t₀ g c n (N u.2 + Measure.dirac u.1) (u.1.1, u.1.2.1))
        * sol ρ w t₀ g c (N u.2 + Measure.dirac u.1) q ^ θ :=
    (hlk.mul (hE.mul hsolNK')).mul (hsolK'.pow_const θ)
  have h0' : ∫⁻ ω, solN ρ w t₀ g c (n + 1) (N ω) q' * sol ρ w t₀ g c (N ω) q ^ θ ∂P
      = ENNReal.ofReal (Real.exp (-(c * (q'.1 - t₀)))) * g q'
          * ∫⁻ ω, sol ρ w t₀ g c (N ω) q ^ θ ∂P
        + ∫⁻ ω, ∫⁻ p, link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
            * solN ρ w t₀ g c n (N ω) (p.1, p.2.1)) * sol ρ w t₀ g c (N ω) q ^ θ ∂(N ω) ∂P := by
    have e1 : ∀ ω, solN ρ w t₀ g c (n + 1) (N ω) q' * sol ρ w t₀ g c (N ω) q ^ θ
        = ENNReal.ofReal (Real.exp (-(c * (q'.1 - t₀)))) * g q' * sol ρ w t₀ g c (N ω) q ^ θ
          + ∫⁻ p, link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
              * solN ρ w t₀ g c n (N ω) (p.1, p.2.1)) * sol ρ w t₀ g c (N ω) q ^ θ ∂(N ω) := by
      intro ω
      have hmω : Measurable fun p : Atom X => link ρ w t₀ q' p
          * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
            * solN ρ w t₀ g c n (N ω) (p.1, p.2.1)) := by
        have h := (hlk.mul (hE.mul hsolN)).comp
          (measurable_id.prodMk measurable_const : Measurable fun p : Atom X => (p, ω))
        exact h
      rw [solN_succ ρ w t₀ g hρ.measurable hw hg.measurable c (N ω) n q', add_mul,
        lintegral_mul_const _ hmω]
    simp_rw [e1]
    rw [lintegral_add_left (hΨ.const_mul _), lintegral_const_mul _ hΨ]
  rw [h0', hM.mecke (fun p m => link ρ w t₀ q' p
    * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1)))) * solN ρ w t₀ g c n m (p.1, p.2.1))
    * sol ρ w t₀ g c m q ^ θ) hF1 hF2]
  refine add_le_add le_rfl (lintegral_mono fun p => ?_)
  by_cases hp : t₀ < p.1 ∧ p.1 < q'.1
  · have hω : Measurable fun ω : Ω => solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
        * sol ρ w t₀ g c (N ω + Measure.dirac p) q ^ θ := by
      have h1 := hsolN.comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω))
      have h2 := hsolK'.comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω))
      exact h1.mul (h2.pow_const θ)
    have e : ∀ ω, link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
          * solN ρ w t₀ g c n (N ω + Measure.dirac p) (p.1, p.2.1))
          * sol ρ w t₀ g c (N ω + Measure.dirac p) q ^ θ
        = link ρ w t₀ q' p * ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
          * (solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
            * sol ρ w t₀ g c (N ω + Measure.dirac p) q ^ θ) := by
      intro ω
      rw [solN_add_dirac ρ w t₀ g c n (N ω) p (p.1, p.2.1) le_rfl]
      ring
    simp_rw [e]
    rw [lintegral_const_mul _ hω, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (lintegral_solN_mul_sol_add_dirac_le ρ w t₀ g hM hρ hw hg hc hC h0 h1 n q p hp.1
        (hp.2.trans_le hq)))
  · rw [show link ρ w t₀ q' p = 0 from ite_eq_right hp]
    simp

/-- **Induction over the number of atoms of the chains.**  For `t₀ ≤ q'.1 ≤ q.1`,
`E[solN_n(q') sol(q)^θ] ≤ g(q') g(q)^θ + κ ∫_{t₀}^{q'.1} Dθ(q.1 - r) b(r) dr`. -/
theorem lintegral_solN_mul_sol_rpow_le
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (hg1 : ∀ q, g q ≤ 1) {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) {Dθ b : ℝ → ℝ≥0∞} (hD : Measurable Dθ) (hb : Measurable b)
    (hρD : ∀ t x y, 0 < t → ρ t x y ^ θ ≤ Dθ t)
    (hbb : ∀ t, t₀ ≤ t →
      1 + (∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ t, Dθ (t - r) * b r ≤ b t)
    (n : ℕ) (q' q : ℝ × X) (hq' : t₀ ≤ q'.1) (hq : q'.1 ≤ q.1) :
    ∫⁻ ω, solN ρ w t₀ g c n (N ω) q' * sol ρ w t₀ g c (N ω) q ^ θ ∂P
      ≤ g q' * g q ^ θ
        + (∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ q'.1, Dθ (q.1 - r) * b r := by
  induction n generalizing q' q with
  | zero => simp [solN]
  | succ n ih =>
    refine (lintegral_solN_succ_mul_sol_rpow_le ρ w t₀ g hM hρ hw hg hc hC h0 h1 n q' q
      hq).trans ?_
    have hφ : Measurable fun r : ℝ => Dθ (q.1 - r) * b r :=
      (hD.comp (measurable_const.sub measurable_id)).mul hb
    have hJ : Measurable fun s : ℝ => ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r :=
      measurable_lintegral_Ioo t₀ hφ
    have hEm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * (q'.1 - s)))) := by
      fun_prop
    have hsol : Measurable fun ω : Ω => sol ρ w t₀ g c (N ω) q := by
      have h := (measurable_sol_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
      exact h
    have hΨ : ∫⁻ ω, sol ρ w t₀ g c (N ω) q ^ θ ∂P ≤ g q ^ θ := by
      refine (lintegral_rpow_le_rpow_lintegral hsol h0 h1).trans ?_
      rw [lintegral_sol ρ w t₀ g hM hρ hw hg hc hC q (hq'.trans hq)]
    have h1h : IsHarmonic ρ lam t₀ (fun _ => 1) := isHarmonic_const_one ρ t₀ hρ
    have hw' : Measurable fun z : ℝ => w z ^ (1 + θ) := hw.pow_const _
    have hint : ∀ p : Atom X,
        link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
          * (∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1) * sol ρ w t₀ g c (N ω) q ^ θ ∂P
            + w p.2.2 ^ θ * ρ (q.1 - p.1) q.2 p.2.1 ^ θ
              * ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
                  * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ ∂P))
        ≤ link ρ w t₀ q' p
            * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1)))) * g q ^ θ * g (p.1, p.2.1))
          + link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
              * ((∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ p.1, Dθ (q.1 - r) * b r) * 1)
          + link ρ (fun z => w z ^ (1 + θ)) t₀ q' p
              * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
                * (Dθ (q.1 - p.1) * b p.1) * 1) := by
      intro p
      by_cases hp : t₀ < p.1 ∧ p.1 < q'.1
      · have i1 := ih (p.1, p.2.1) q hp.1.le (hp.2.le.trans hq)
        have i2 := ih (p.1, p.2.1) (p.1, p.2.1) hp.1.le le_rfl
        have hgg : g (p.1, p.2.1) * g (p.1, p.2.1) ^ θ ≤ 1 :=
          mul_le_one' (hg1 _) (ENNReal.rpow_le_one (hg1 _) h0.le)
        have i2' : ∫⁻ ω, solN ρ w t₀ g c n (N ω) (p.1, p.2.1)
            * sol ρ w t₀ g c (N ω) (p.1, p.2.1) ^ θ ∂P ≤ b p.1 :=
          i2.trans ((add_le_add hgg le_rfl).trans (hbb p.1 hp.1.le))
        have i3 := hρD (q.1 - p.1) q.2 p.2.1 (by linarith [hp.2])
        have hlw : link ρ (fun z => w z ^ (1 + θ)) t₀ q' p
            = link ρ w t₀ q' p * w p.2.2 ^ θ := by
          rw [show link ρ (fun z => w z ^ (1 + θ)) t₀ q' p
              = w p.2.2 ^ (1 + θ) * ρ (q'.1 - p.1) q'.2 p.2.1 from ite_eq_left hp,
            show link ρ w t₀ q' p = w p.2.2 * ρ (q'.1 - p.1) q'.2 p.2.1 from ite_eq_left hp,
            ENNReal.rpow_add_of_nonneg _ _ zero_le_one h0.le, ENNReal.rpow_one]
          ring
        rw [hlw]
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (add_le_add i1 (mul_le_mul' (mul_le_mul' le_rfl i3) i2')))).trans (le_of_eq ?_)
        ring
      · rw [show link ρ w t₀ q' p = 0 from ite_eq_right hp,
          show link ρ (fun z => w z ^ (1 + θ)) t₀ q' p = 0 from ite_eq_right hp]
        simp
    have hmA : Measurable fun p : Atom X => link ρ w t₀ q' p
        * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1)))) * g q ^ θ * g (p.1, p.2.1)) := by
      have h1 := (measurable_link ρ w t₀ hρ.measurable hw).comp
        (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q', p))
      have h2 := hg.measurable.comp (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))
      exact h1.mul (((hEm.comp measurable_fst).mul_const _).mul h2)
    have hmB : Measurable fun p : Atom X => link ρ w t₀ q' p
        * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
          * ((∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ p.1, Dθ (q.1 - r) * b r) * 1) := by
      have h1 := (measurable_link ρ w t₀ hρ.measurable hw).comp
        (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q', p))
      exact h1.mul (((hEm.comp measurable_fst).mul
        ((hJ.comp measurable_fst).const_mul _)).mul_const _)
    have hA : ∫⁻ p, link ρ w t₀ q' p
          * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1)))) * g q ^ θ * g (p.1, p.2.1))
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        = g q' * g q ^ θ * ENNReal.ofReal (1 - Real.exp (-(c * (q'.1 - t₀)))) := by
      rw [lintegral_link_mul ρ w t₀ g hρ hw hg q'
        (G := fun s => ENNReal.ofReal (Real.exp (-(c * (q'.1 - s)))) * g q ^ θ)
        (hEm.mul_const _), hC, lintegral_mul_const _ hEm, ← lintegral_Ioo_exp_sub hc hq']
      ring
    have hB : ∫⁻ p, link ρ w t₀ q' p * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1))))
          * ((∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ p.1, Dθ (q.1 - r) * b r) * 1)
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        = (∫⁻ z, w z ^ (1 + θ) ∂ν) * (ENNReal.ofReal c
          * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
            * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r) := by
      rw [lintegral_link_mul ρ w t₀ (fun _ => 1) hρ hw h1h q'
        (G := fun s => ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
          * ((∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r))
        (hEm.mul (hJ.const_mul _)), hC]
      have e : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
            * ((∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r)
          = (∫⁻ z, w z ^ (1 + θ) ∂ν) * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
            * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r) := fun s => by ring
      have hEJ : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
          * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r := hEm.mul hJ
      simp_rw [e]
      rw [lintegral_const_mul _ hEJ]
      ring
    have hCC : ∫⁻ p, link ρ (fun z => w z ^ (1 + θ)) t₀ q' p
          * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1)))) * (Dθ (q.1 - p.1) * b p.1) * 1)
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        = (∫⁻ z, w z ^ (1 + θ) ∂ν)
          * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
            * (Dθ (q.1 - s) * b s) := by
      rw [lintegral_link_mul ρ (fun z => w z ^ (1 + θ)) t₀ (fun _ => 1) hρ hw' h1h q'
        (G := fun s => ENNReal.ofReal (Real.exp (-(c * (q'.1 - s)))) * (Dθ (q.1 - s) * b s))
        (hEm.mul hφ), mul_one]
    refine (add_le_add (mul_le_mul' le_rfl hΨ) (lintegral_mono hint)).trans (le_of_eq ?_)
    have hmC : Measurable fun p : Atom X => link ρ (fun z => w z ^ (1 + θ)) t₀ q' p
        * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - p.1)))) * (Dθ (q.1 - p.1) * b p.1) * 1) := by
      have h1 := (measurable_link ρ (fun z => w z ^ (1 + θ)) t₀ hρ.measurable hw').comp
        (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q', p))
      exact h1.mul (((hEm.comp measurable_fst).mul (hφ.comp measurable_fst)).mul_const _)
    rw [lintegral_add_right _ hmC, lintegral_add_left hmA, hA, hB, hCC]
    have hx : Real.exp (-(c * (q'.1 - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr hq')))
    have hone : ENNReal.ofReal (Real.exp (-(c * (q'.1 - t₀))))
        + ENNReal.ofReal (1 - Real.exp (-(c * (q'.1 - t₀)))) = 1 := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hx)]
      simp
    have hsum := lintegral_Ioo_exp_mul_lintegral_Ioo t₀ hc hφ q'.1
    calc ENNReal.ofReal (Real.exp (-(c * (q'.1 - t₀)))) * g q' * g q ^ θ
          + (g q' * g q ^ θ * ENNReal.ofReal (1 - Real.exp (-(c * (q'.1 - t₀))))
            + (∫⁻ z, w z ^ (1 + θ) ∂ν) * (ENNReal.ofReal c
              * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
                * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r)
            + (∫⁻ z, w z ^ (1 + θ) ∂ν)
              * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
                * (Dθ (q.1 - s) * b s))
        = g q' * g q ^ θ * (ENNReal.ofReal (Real.exp (-(c * (q'.1 - t₀))))
              + ENNReal.ofReal (1 - Real.exp (-(c * (q'.1 - t₀)))))
            + (∫⁻ z, w z ^ (1 + θ) ∂ν) * (ENNReal.ofReal c
                * (∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
                  * ∫⁻ r in Ioo t₀ s, Dθ (q.1 - r) * b r)
              + ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(c * (q'.1 - s))))
                * (Dθ (q.1 - s) * b s)) := by ring
      _ = _ := by rw [hone, hsum, mul_one]

/-- **Moment bound.**  If `ρ_t(x,y)^θ ≤ Dθ(t)`, `g ≤ 1`, `κ = ∫ w^{1+θ} dν`, and
`1 + κ ∫_{t₀}^t Dθ(t - r) b(r) dr ≤ b(t)` for all `t ≥ t₀`, then
`E[sol(t,x)^{1+θ}] ≤ b(t)`. -/
theorem lintegral_sol_rpow_le
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (hg1 : ∀ q, g q ≤ 1) {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) {Dθ b : ℝ → ℝ≥0∞} (hD : Measurable Dθ) (hb : Measurable b)
    (hρD : ∀ t x y, 0 < t → ρ t x y ^ θ ≤ Dθ t)
    (hbb : ∀ t, t₀ ≤ t →
      1 + (∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ t, Dθ (t - r) * b r ≤ b t)
    (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g c (N ω) q ^ (1 + θ) ∂P ≤ b q.1 := by
  have hch : ∀ k, Measurable fun ω : Ω => chain ρ w t₀ g (N ω) k q := fun k => by
    have h := (measurable_chain_kernel ρ w t₀ g hρ.measurable hw hg.measurable N k).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hsol : Measurable fun ω : Ω => sol ρ w t₀ g c (N ω) q := by
    have h := (measurable_sol_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hterm : ∀ k, Measurable fun ω : Ω => ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀))))
      * chain ρ w t₀ g (N ω) k q * sol ρ w t₀ g c (N ω) q ^ θ := fun k =>
    ((hch k).const_mul _).mul (hsol.pow_const θ)
  have e : ∀ ω, sol ρ w t₀ g c (N ω) q ^ (1 + θ)
      = ∑' k, ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀))))
        * chain ρ w t₀ g (N ω) k q * sol ρ w t₀ g c (N ω) q ^ θ := by
    intro ω
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one h0.le, ENNReal.rpow_one,
      ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rfl
  simp_rw [e]
  rw [lintegral_tsum fun k => (hterm k).aemeasurable, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [← lintegral_finsetSum _ fun k _ => hterm k]
  have e2 : ∀ ω, ∑ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀))))
        * chain ρ w t₀ g (N ω) k q * sol ρ w t₀ g c (N ω) q ^ θ
      = solN ρ w t₀ g c n (N ω) q * sol ρ w t₀ g c (N ω) q ^ θ := by
    intro ω
    unfold solN
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [e2]
  refine (lintegral_solN_mul_sol_rpow_le ρ w t₀ g hM hρ hw hg hg1 hc hC h0 h1 hD hb hρD hbb n q
    q hq le_rfl).trans ?_
  exact (add_le_add (mul_le_one' (hg1 q) (ENNReal.rpow_le_one (hg1 q) h0.le)) le_rfl).trans
    (hbb q.1 hq)

end Moment

end StablePAM
