/-
Cut-off solutions of a parabolic Anderson model driven by a Poisson random measure, in an
abstract form (Section 2.1 of the manuscript).

Data: transition densities `ρ t x y` on a space `X` with reference measure `lam`
(`IsTransitionDensity`), a weight `w` of the marks, a starting time `t₀`, and a function `g`
that is propagated by `ρ` (`IsHarmonic`).  A configuration is a measure `m` on
`Atom X = ℝ × X × ℝ` (time, position, mark).

* `chain m n (r, x)`: the sum over the chains of `n` atoms of `m` with times in `(t₀, r)`,
  `∑ g(τ₁, η₁) ∏_j w(ζ_j) ρ_{τ_{j+1} - τ_j}(η_{j+1}, η_j)`, with `(τ_{n+1}, η_{n+1}) = (r, x)`;
* `sol c m (r, x) = e^{-c (r - t₀)} ∑_n chain m n (r, x)`.

With `ρ` the heat kernel, `w(z) = β z 1_I(z)`, `t₀ = 0`, `g = 1` and `c = m_I`, `sol` is the
series (2.4) for `u_I`; with `t₀ = s`, `g(t, x) = ρ_{t-s}(x - y)` it is the series (2.11)
for `𝒵_I(s, y; t, x)`.

Main results, for a random measure `N` that satisfies the Mecke equation with intensity
`ds lam(dy) ν(dz)` and `∫ w dν = c`:
* `lintegral_chain`: `E[chain N n (r,x)] = c^n (r - t₀)^n / n! · g(r,x)`;
* `lintegral_sol`: `E[sol c N (r,x)] = g(r,x)`;
* `sol_mild`: the mild equation, at every s-finite configuration;
* `lintegral_sol_sub_le`: comparison of two weights `w₁ ≤ w₂` in `L¹`.
-/
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PoissonRM.Mecke
import PoissonRM.FiniteIntensity

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {X : Type*} [MeasurableSpace X]

/-- An atom of the noise: time, position, mark. -/
abbrev Atom (X : Type*) := ℝ × X × ℝ

/-- Transition densities `ρ t x y` with respect to `lam`. -/
structure IsTransitionDensity (ρ : ℝ → X → X → ℝ≥0∞) (lam : Measure X) : Prop where
  measurable : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2
  lintegral_eq_one : ∀ t x, 0 < t → ∫⁻ y, ρ t x y ∂lam = 1
  chapman_kolmogorov : ∀ s t x y, 0 < s → 0 < t →
    ∫⁻ z, ρ s x z * ρ t z y ∂lam = ρ (s + t) x y

/-- `g` is propagated by `ρ` after time `t₀`. -/
structure IsHarmonic (ρ : ℝ → X → X → ℝ≥0∞) (lam : Measure X) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞) :
    Prop where
  measurable : Measurable g
  lintegral_eq : ∀ s r x, t₀ < s → s < r → ∫⁻ y, ρ (r - s) x y * g (s, y) ∂lam = g (r, x)

variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)

/-- `link (r,x) (s,y,z) = 1_{t₀<s<r} w(z) ρ_{r-s}(x,y)`. -/
noncomputable def link (q : ℝ × X) (p : Atom X) : ℝ≥0∞ :=
  if t₀ < p.1 ∧ p.1 < q.1 then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0

omit [MeasurableSpace X] in
lemma link_of_mem {r s : ℝ} {x y : X} {z : ℝ} (h : t₀ < s ∧ s < r) :
    link ρ w t₀ (r, x) (s, y, z) = w z * ρ (r - s) x y := ite_eq_left h

omit [MeasurableSpace X] in
lemma link_of_not_mem {r s : ℝ} {x y : X} {z : ℝ} (h : ¬(t₀ < s ∧ s < r)) :
    link ρ w t₀ (r, x) (s, y, z) = 0 := ite_eq_right h

lemma measurable_link (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) : Measurable fun u : (ℝ × X) × Atom X => link ρ w t₀ u.1 u.2 := by
  unfold link
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  · have h1 : Measurable fun u : (ℝ × X) × Atom X => (u.1.1 - u.2.1, u.1.2, u.2.2.1) := by
      fun_prop
    have h2 : Measurable fun u : (ℝ × X) × Atom X => u.2.2.2 := by fun_prop
    exact (hw.comp h2).mul (hρ.comp h1)

/-- The sum over chains of `n` atoms, defined by recursion on the last atom. -/
noncomputable def chain (m : Measure (Atom X)) : ℕ → ℝ × X → ℝ≥0∞
  | 0 => g
  | n + 1 => fun q => ∫⁻ p, link ρ w t₀ q p * chain m n (p.1, p.2.1) ∂m

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_chain_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] (n : ℕ) :
    Measurable fun u : (ℝ × X) × Ω => chain ρ w t₀ g (N u.2) n u.1 := by
  induction n with
  | zero => exact hg.comp measurable_fst
  | succ n ih =>
    have hf : Measurable fun v : ((ℝ × X) × Ω) × Atom X =>
        link ρ w t₀ v.1.1 v.2 * chain ρ w t₀ g (N v.1.2) n (v.2.1, v.2.2.1) :=
      ((measurable_link ρ w t₀ hρ hw).comp
        (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => (v.1.1, v.2))).mul
      (ih.comp (by fun_prop :
        Measurable fun v : ((ℝ × X) × Ω) × Atom X => ((v.2.1, v.2.2.1), v.1.2)))
    have := Measurable.lintegral_kernel_prod_right' (κ := N.comap Prod.snd measurable_snd) hf
    simpa only [chain, Kernel.comap_apply] using this

lemma measurable_chain (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m : Measure (Atom X)) [SFinite m] (n : ℕ) :
    Measurable (chain ρ w t₀ g m n) := by
  have h := (measurable_chain_kernel ρ w t₀ g hρ hw hg (Kernel.const Unit m) n).comp
    (measurable_id.prodMk measurable_const : Measurable fun q : ℝ × X => (q, ()))
  simp only [Kernel.const_apply] at h
  exact h

/-- An atom at a time `≥ r` does not change the chain sums at time `r`. -/
lemma chain_add_dirac [MeasurableSingletonClass X] (m : Measure (Atom X)) (p₀ : Atom X) (n : ℕ)
    (q : ℝ × X) (h : q.1 ≤ p₀.1) :
    chain ρ w t₀ g (m + Measure.dirac p₀) n q = chain ρ w t₀ g m n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [chain]
    rw [lintegral_add_measure, lintegral_dirac]
    have h0 : link ρ w t₀ q p₀ = 0 := ite_eq_right fun hc => (not_lt.mpr h) hc.2
    rw [h0, zero_mul, add_zero]
    refine lintegral_congr fun p => ?_
    by_cases hp : t₀ < p.1 ∧ p.1 < q.1
    · rw [ih (p.1, p.2.1) (hp.2.le.trans h)]
    · rw [show link ρ w t₀ q p = 0 from ite_eq_right hp, zero_mul, zero_mul]

/-! ### Expectation of the chain sums -/

/-- `∫_{t₀}^r (s - t₀)^n / n! ds = (r - t₀)^{n+1} / (n+1)!`, as a lower integral. -/
lemma lintegral_Ioo_pow (r : ℝ) (n : ℕ) :
    ∫⁻ s in Ioo t₀ r, ENNReal.ofReal (max (s - t₀) 0 ^ n / n.factorial)
      = ENNReal.ofReal (max (r - t₀) 0 ^ (n + 1) / (n + 1).factorial) := by
  rcases le_or_gt r t₀ with h | h
  · rw [Ioo_eq_empty (not_lt.mpr h)]
    simp [max_eq_right (sub_nonpos.mpr h)]
  · have hint : IntervalIntegrable (fun s : ℝ => (s - t₀) ^ n / n.factorial) volume t₀ r :=
      (by fun_prop : Continuous fun s : ℝ => (s - t₀) ^ n / n.factorial).intervalIntegrable _ _
    have h1 : ∫⁻ s in Ioo t₀ r, ENNReal.ofReal (max (s - t₀) 0 ^ n / n.factorial)
        = ∫⁻ s in Ioo t₀ r, ENNReal.ofReal ((s - t₀) ^ n / n.factorial) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs => by
        rw [max_eq_left (sub_nonneg.mpr hs.1.le)]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h.le]
    · congr 1
      rw [max_eq_left (sub_nonneg.mpr h.le), intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun u => u ^ n) t₀, integral_pow]
      simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, sub_zero]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    · exact hint.1.mono_set Ioo_subset_Ioc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs =>
        div_nonneg (pow_nonneg (sub_nonneg.mpr hs.1.le) n) (Nat.cast_nonneg _))

variable {lam : Measure X} {ν : Measure ℝ}

/-- Integration of one link against the intensity `ds λ(dy) ν(dz)`. -/
lemma lintegral_link_mul [SFinite lam] [SFinite ν] (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (q : ℝ × X) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ p, link ρ w t₀ q p * (G p.1 * g (p.1, p.2.1)) ∂((volume : Measure ℝ).prod (lam.prod ν))
      = (∫⁻ z, w z ∂ν) * g q * ∫⁻ s in Ioo t₀ q.1, G s := by
  obtain ⟨r, x⟩ := q
  have hmeas : Measurable fun p : Atom X =>
      link ρ w t₀ (r, x) p * (G p.1 * g (p.1, p.2.1)) :=
    ((measurable_link ρ w t₀ hρ.measurable hw).comp
        (measurable_const.prodMk measurable_id)).mul
      ((hG.comp measurable_fst).mul (hg.measurable.comp
        (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have key : ∀ s, ∫⁻ yz : X × ℝ, link ρ w t₀ (r, x) (s, yz) * (G s * g (s, yz.1)) ∂(lam.prod ν)
      = (Ioo t₀ r).indicator (fun s => (∫⁻ z, w z ∂ν) * g (r, x) * G s) s := by
    intro s
    have hsec : Measurable fun yz : X × ℝ =>
        link ρ w t₀ (r, x) (s, yz) * (G s * g (s, yz.1)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hsec.aemeasurable]
    by_cases hs : t₀ < s ∧ s < r
    · simp only [link_of_mem ρ w t₀ hs]
      have h1 : ∀ y, ∫⁻ z, w z * ρ (r - s) x y * (G s * g (s, y)) ∂ν
          = (∫⁻ z, w z ∂ν) * (G s * (ρ (r - s) x y * g (s, y))) := by
        intro y
        rw [← lintegral_mul_const _ hw]
        exact lintegral_congr fun z => by ring
      have hy : Measurable fun y : X => ρ (r - s) x y * g (s, y) :=
        (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (r - s, x, y))).mul
          (hg.measurable.comp (by fun_prop : Measurable fun y : X => (s, y)))
      simp_rw [h1]
      rw [lintegral_const_mul _ (hy.const_mul _), lintegral_const_mul _ hy,
        hg.lintegral_eq s r x hs.1 hs.2, indicator_of_mem (show s ∈ Ioo t₀ r from hs)]
      ring
    · simp only [link_of_not_mem ρ w t₀ hs, zero_mul, lintegral_zero,
        indicator_of_notMem (show s ∉ Ioo t₀ r from hs)]
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hG]

/-- **Mean of the chain sums.** `E[chain_n(r,x)] = (∫ w dν)^n (r - t₀)^n / n! · g(r,x)`. -/
theorem lintegral_chain [SFinite lam] [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (n : ℕ) (q : ℝ × X) :
    ∫⁻ ω, chain ρ w t₀ g (N ω) n q ∂P
      = (∫⁻ z, w z ∂ν) ^ n * ENNReal.ofReal (max (q.1 - t₀) 0 ^ n / n.factorial) * g q := by
  induction n generalizing q with
  | zero => simp [chain]
  | succ n ih =>
    have hch : Measurable fun u : Atom X × Ω => chain ρ w t₀ g (N u.2) n (u.1.1, u.1.2.1) :=
      (measurable_chain_kernel ρ w t₀ g hρ.measurable hw hg.measurable N n).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
    have hF1 : Measurable fun u : Atom X × Ω =>
        link ρ w t₀ q u.1 * chain ρ w t₀ g (N u.2) n (u.1.1, u.1.2.1) :=
      ((measurable_link ρ w t₀ hρ.measurable hw).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => (q, u.1))).mul hch
    have hF2 : Measurable fun u : Atom X × Ω =>
        link ρ w t₀ q u.1 * chain ρ w t₀ g (N u.2 + Measure.dirac u.1) n (u.1.1, u.1.2.1) := by
      have : (fun u : Atom X × Ω =>
          link ρ w t₀ q u.1 * chain ρ w t₀ g (N u.2 + Measure.dirac u.1) n (u.1.1, u.1.2.1))
          = fun u => link ρ w t₀ q u.1 * chain ρ w t₀ g (N u.2) n (u.1.1, u.1.2.1) := by
        funext u
        rw [chain_add_dirac ρ w t₀ g (N u.2) u.1 n (u.1.1, u.1.2.1) le_rfl]
      rw [this]
      exact hF1
    refine (hM.mecke (fun p m => link ρ w t₀ q p * chain ρ w t₀ g m n (p.1, p.2.1))
      hF1 hF2).trans ?_
    have h3 : ∀ p : Atom X,
        ∫⁻ ω, link ρ w t₀ q p * chain ρ w t₀ g (N ω + Measure.dirac p) n (p.1, p.2.1) ∂P
        = link ρ w t₀ q p * (((∫⁻ z, w z ∂ν) ^ n
            * ENNReal.ofReal (max (p.1 - t₀) 0 ^ n / n.factorial)) * g (p.1, p.2.1)) := by
      intro p
      simp_rw [chain_add_dirac ρ w t₀ g _ p n (p.1, p.2.1) le_rfl]
      have hω : Measurable fun ω : Ω => chain ρ w t₀ g (N ω) n (p.1, p.2.1) :=
        hch.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω))
      rw [lintegral_const_mul _ hω, ih]
    simp_rw [h3]
    rw [lintegral_link_mul ρ w t₀ g hρ hw hg q
      (G := fun s => (∫⁻ z, w z ∂ν) ^ n * ENNReal.ofReal (max (s - t₀) 0 ^ n / n.factorial))
      (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_Ioo_pow, pow_succ]
    ring

/-! ### The solution: definition, measurability, mean -/

/-- `sol c m (r,x) = e^{-c (r - t₀)} ∑_n chain_n(r,x)`. -/
noncomputable def sol (c : ℝ) (m : Measure (Atom X)) (q : ℝ × X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * ∑' n, chain ρ w t₀ g m n q

lemma measurable_sol_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] :
    Measurable fun u : (ℝ × X) × Ω => sol ρ w t₀ g c (N u.2) u.1 := by
  unfold sol
  exact (by fun_prop : Measurable fun u : (ℝ × X) × Ω =>
      ENNReal.ofReal (Real.exp (-(c * (u.1.1 - t₀))))).mul
    (Measurable.tsum fun n => measurable_chain_kernel ρ w t₀ g hρ hw hg N n)

lemma measurable_sol (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ) (m : Measure (Atom X)) [SFinite m] :
    Measurable (sol ρ w t₀ g c m) := by
  have h := (measurable_sol_kernel ρ w t₀ g hρ hw hg c (Kernel.const Unit m)).comp
    (measurable_id.prodMk measurable_const : Measurable fun q : ℝ × X => (q, ()))
  simp only [Kernel.const_apply] at h
  exact h

/-- **Mean of the solution.** If `∫ w dν = c`, then `E[sol(r,x)] = g(r,x)` for `r ≥ t₀`. -/
theorem lintegral_sol [SFinite lam] [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g c (N ω) q ∂P = g q := by
  have hmeas : ∀ n, Measurable fun ω : Ω => chain ρ w t₀ g (N ω) n q := fun n =>
    (measurable_chain_kernel ρ w t₀ g hρ.measurable hw hg.measurable N n).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
  simp only [sol]
  rw [lintegral_const_mul _ (Measurable.tsum hmeas),
    lintegral_tsum fun n => (hmeas n).aemeasurable]
  simp_rw [lintegral_chain ρ w t₀ g hM hρ hw hg, hC, max_eq_left (sub_nonneg.mpr hq)]
  have hd0 : 0 ≤ q.1 - t₀ := sub_nonneg.mpr hq
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal c ^ n * ENNReal.ofReal ((q.1 - t₀) ^ n / n.factorial) * g q
      = ENNReal.ofReal ((c * (q.1 - t₀)) ^ n / n.factorial) * g q := by
    intro n
    rw [← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (pow_nonneg hc n), mul_pow, mul_div_assoc]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← mul_assoc]
  have hsum : HasSum (fun n : ℕ => (c * (q.1 - t₀)) ^ n / n.factorial)
      (Real.exp (c * (q.1 - t₀))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * (q.1 - t₀))
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (pow_nonneg (mul_nonneg hc hd0) n) (Nat.cast_nonneg _)) hsum.summable,
    hsum.tsum_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- The solution is finite almost surely. -/
theorem ae_sol_lt_top [SFinite lam] [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    {c : ℝ} (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) (q : ℝ × X) (hq : t₀ ≤ q.1)
    (hgq : g q ≠ ∞) : ∀ᵐ ω ∂P, sol ρ w t₀ g c (N ω) q < ∞ := by
  have hmeas := (measurable_sol_kernel ρ w t₀ g hρ.measurable hw hg.measurable c N).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
  have hint : ∫⁻ ω, sol ρ w t₀ g c (N ω) q ∂P ≠ ∞ := by
    rw [lintegral_sol ρ w t₀ g hM hρ hw hg hc hC q hq]
    exact hgq
  exact ae_lt_top hmeas hint

/-! ### The mild equation -/

/-- `c ∫_a^b e^{-c(s-t₀)} ds = e^{-c(a-t₀)} - e^{-c(b-t₀)}`, as a lower integral. -/
lemma lintegral_Ioo_exp {c : ℝ} (hc : 0 ≤ c) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal c * ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.exp (-(c * (s - t₀))))
      = ENNReal.ofReal (Real.exp (-(c * (a - t₀))) - Real.exp (-(c * (b - t₀)))) := by
  have hcont : Continuous fun s : ℝ => Real.exp (-(c * (s - t₀))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont.intervalIntegrable a b).1.mono_set Ioo_subset_Ioc_self)
      (ae_of_all _ fun s => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul hc, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun s : ℝ => -Real.exp (-(c * (s - t₀))))
      (c * Real.exp (-(c * (s - t₀)))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(c * (s - t₀))) (-c) s := by
      have h := (((hasDerivAt_id s).sub_const t₀).const_mul c).neg
      simp only [mul_one] at h
      exact h
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ => c * Real.exp (-(c * (s - t₀)))).intervalIntegrable
      a b)]
  ring

/-- Chapman–Kolmogorov applied to one link. -/
lemma lintegral_rho_mul_link (hρ : IsTransitionDensity ρ lam) {r s : ℝ}
    (hsr : s < r) (x : X) (τ : ℝ) (η : X) (ζ : ℝ) :
    ∫⁻ y, ρ (r - s) x y * link ρ w t₀ (s, y) (τ, η, ζ) ∂lam
      = if t₀ < τ ∧ τ < s then w ζ * ρ (r - τ) x η else 0 := by
  by_cases h : t₀ < τ ∧ τ < s
  · simp only [link_of_mem ρ w t₀ h]
    rw [ite_eq_left h]
    have e : ∀ y, ρ (r - s) x y * (w ζ * ρ (s - τ) y η)
        = w ζ * (ρ (r - s) x y * ρ (s - τ) y η) := fun y => by ring
    have hm : Measurable fun y : X => ρ (r - s) x y * ρ (s - τ) y η :=
      (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (r - s, x, y))).mul
        (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (s - τ, y, η)))
    simp_rw [e]
    rw [lintegral_const_mul _ hm,
      hρ.chapman_kolmogorov (r - s) (s - τ) x η (sub_pos.mpr hsr) (sub_pos.mpr h.2)]
    congr 2
    ring
  · simp only [link_of_not_mem ρ w t₀ h, mul_zero, lintegral_zero]
    rw [ite_eq_right h]

/-- The mild equation for the chain sums of order `n + 1`. -/
lemma mild_succ [SFinite lam] (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (hg : Measurable g) (m : Measure (Atom X)) [SFinite m] {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (q : ℝ × X) :
    ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * chain ρ w t₀ g m (n + 1) q
      + ENNReal.ofReal c * ∫⁻ s in Ioo t₀ q.1, ∫⁻ y, ρ (q.1 - s) q.2 y *
          (ENNReal.ofReal (Real.exp (-(c * (s - t₀)))) * chain ρ w t₀ g m (n + 1) (s, y)) ∂lam
      = ∫⁻ p, link ρ w t₀ q p *
          (ENNReal.ofReal (Real.exp (-(c * (p.1 - t₀)))) * chain ρ w t₀ g m n (p.1, p.2.1)) ∂m := by
  obtain ⟨r, x⟩ := q
  let E : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(c * (s - t₀))))
  let A : Atom X → ℝ≥0∞ := fun p => chain ρ w t₀ g m n (p.1, p.2.1)
  let J : ℝ → Atom X → ℝ≥0∞ := fun s p =>
    if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (r - p.1) x p.2.1 else 0
  have hEm : Measurable E := by fun_prop
  have hAm : Measurable A := (measurable_chain ρ w t₀ g hρ.measurable hw hg m n).comp
    (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))
  have hlink : Measurable fun u : (ℝ × X) × Atom X => link ρ w t₀ u.1 u.2 :=
    measurable_link ρ w t₀ hρ.measurable hw
  have hJm : Measurable fun u : ℝ × Atom X => J u.1 u.2 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
    · exact (hw.comp (by fun_prop : Measurable fun u : ℝ × Atom X => u.2.2.2)).mul
        (hρ.measurable.comp
          (by fun_prop : Measurable fun u : ℝ × Atom X => (r - u.2.1, x, u.2.2.1)))
  -- the inner integral, for `s < r`
  have step1 : ∀ s, s < r →
      ∫⁻ y, ρ (r - s) x y * (E s * chain ρ w t₀ g m (n + 1) (s, y)) ∂lam
        = ∫⁻ p, E s * (J s p * A p) ∂m := by
    intro s hs
    have e1 : ∀ y, ρ (r - s) x y * (E s * chain ρ w t₀ g m (n + 1) (s, y))
        = ∫⁻ p, ρ (r - s) x y * (E s * (link ρ w t₀ (s, y) p * A p)) ∂m := by
      intro y
      have hmp : Measurable fun p : Atom X => link ρ w t₀ (s, y) p * A p :=
        (hlink.comp (measurable_const.prodMk measurable_id)).mul hAm
      rw [lintegral_const_mul _ (hmp.const_mul _), lintegral_const_mul _ hmp]
      rfl
    simp_rw [e1]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      obtain ⟨τ, η, ζ⟩ := p
      have hmy : Measurable fun y : X => ρ (r - s) x y * link ρ w t₀ (s, y) (τ, η, ζ) :=
        (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (r - s, x, y))).mul
          (hlink.comp (by fun_prop : Measurable fun y : X => ((s, y), (τ, η, ζ))))
      have e2 : ∀ y, ρ (r - s) x y * (E s * (link ρ w t₀ (s, y) (τ, η, ζ) * A (τ, η, ζ)))
          = E s * ((ρ (r - s) x y * link ρ w t₀ (s, y) (τ, η, ζ)) * A (τ, η, ζ)) :=
        fun y => by ring
      simp_rw [e2]
      rw [lintegral_const_mul _ (hmy.mul_const _), lintegral_mul_const _ hmy,
        lintegral_rho_mul_link ρ w t₀ hρ hs x τ η ζ]
    · refine Measurable.aemeasurable ?_
      exact (hρ.measurable.comp
          (by fun_prop : Measurable fun u : X × Atom X => (r - s, x, u.1))).mul
        (measurable_const.mul ((hlink.comp
          (by fun_prop : Measurable fun u : X × Atom X => ((s, u.1), u.2))).mul
          (hAm.comp measurable_snd)))
  -- the compensator term
  have step2 : ENNReal.ofReal c * ∫⁻ s in Ioo t₀ r, ∫⁻ y, ρ (r - s) x y *
        (E s * chain ρ w t₀ g m (n + 1) (s, y)) ∂lam
      = ∫⁻ p, link ρ w t₀ (r, x) p * (ENNReal.ofReal (Real.exp (-(c * (p.1 - t₀)))
          - Real.exp (-(c * (r - t₀)))) * A p) ∂m := by
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun s hs => step1 s hs.2),
      lintegral_lintegral_swap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · refine lintegral_congr fun p => ?_
      obtain ⟨τ, η, ζ⟩ := p
      by_cases h : t₀ < τ ∧ τ < r
      · rw [link_of_mem ρ w t₀ h]
        have e3 : ∀ s, (Ioo t₀ r).indicator (fun s => E s * (J s (τ, η, ζ) * A (τ, η, ζ))) s
            = (Ioo τ r).indicator (fun s => E s * (w ζ * ρ (r - τ) x η * A (τ, η, ζ))) s := by
          intro s
          by_cases hs : τ < s ∧ s < r
          · have hs' : s ∈ Ioo t₀ r := ⟨h.1.trans hs.1, hs.2⟩
            rw [indicator_of_mem hs', indicator_of_mem (show s ∈ Ioo τ r from hs)]
            simp only [J, h.1, hs.1, and_self, ite_true]
          · rw [indicator_of_notMem (show s ∉ Ioo τ r from hs)]
            by_cases hs' : s ∈ Ioo t₀ r
            · rw [indicator_of_mem hs']
              have hτs : ¬τ < s := fun hc => hs ⟨hc, hs'.2⟩
              simp only [J, hτs, and_false, ite_false, zero_mul, mul_zero]
            · rw [indicator_of_notMem hs']
        rw [← lintegral_indicator measurableSet_Ioo]
        simp_rw [e3]
        rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hEm, ← mul_assoc,
          lintegral_Ioo_exp t₀ hc h.2.le]
        ring
      · rw [link_of_not_mem ρ w t₀ h, zero_mul]
        have h0 : ∀ s ∈ Ioo t₀ r, E s * (J s (τ, η, ζ) * A (τ, η, ζ)) = 0 := by
          intro s hs
          have hn : ¬(t₀ < τ ∧ τ < s) := fun hc => h ⟨hc.1, hc.2.trans hs.2⟩
          simp only [J, hn, ite_false, zero_mul, mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo h0]
        simp
    · refine Measurable.aemeasurable ?_
      exact (hEm.comp measurable_fst).mul (hJm.mul (hAm.comp measurable_snd))
  have step3 : E r * chain ρ w t₀ g m (n + 1) (r, x)
      = ∫⁻ p, link ρ w t₀ (r, x) p * (E r * A p) ∂m := by
    simp only [chain]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun p => by ring
  have hm3 : Measurable fun p : Atom X => link ρ w t₀ (r, x) p * (E r * A p) :=
    (hlink.comp (measurable_const.prodMk measurable_id)).mul (hAm.const_mul _)
  change E r * chain ρ w t₀ g m (n + 1) (r, x) + ENNReal.ofReal c * ∫⁻ s in Ioo t₀ r,
    ∫⁻ y, ρ (r - s) x y * (E s * chain ρ w t₀ g m (n + 1) (s, y)) ∂lam = _
  rw [step3, step2, ← lintegral_add_left hm3]
  refine lintegral_congr fun p => ?_
  obtain ⟨τ, η, ζ⟩ := p
  by_cases h : t₀ < τ ∧ τ < r
  · have hle : Real.exp (-(c * (r - t₀))) ≤ Real.exp (-(c * (τ - t₀))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [h.2]) hc))
    have hE : E r + ENNReal.ofReal (Real.exp (-(c * (τ - t₀))) - Real.exp (-(c * (r - t₀))))
        = ENNReal.ofReal (Real.exp (-(c * (τ - t₀)))) := by
      simp only [E]
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hle)]
      congr 1
      ring
    rw [← mul_add, ← add_mul, hE]
  · simp [link_of_not_mem ρ w t₀ h]

/-- **Mild equation.** For every s-finite configuration `m` and `r ≥ t₀`,
`u(r,x) + c ∫_{t₀}^r ∫ ρ_{r-s}(x,y) u(s,y) λ(dy) ds = g(r,x) + ∫ 1_{t₀<s<r} w(z) ρ_{r-s}(x,y) u(s,y) m(ds,dy,dz)`.
This is the mild equation with the compensator `c ds λ(dy)` moved to the left-hand side. -/
theorem sol_mild [SFinite lam] (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (hg : IsHarmonic ρ lam t₀ g) (m : Measure (Atom X)) [SFinite m] {c : ℝ} (hc : 0 ≤ c)
    (q : ℝ × X) (hq : t₀ ≤ q.1) :
    sol ρ w t₀ g c m q
      + ENNReal.ofReal c * ∫⁻ s in Ioo t₀ q.1, ∫⁻ y, ρ (q.1 - s) q.2 y * sol ρ w t₀ g c m (s, y) ∂lam
      = g q + ∫⁻ p, link ρ w t₀ q p * sol ρ w t₀ g c m (p.1, p.2.1) ∂m := by
  obtain ⟨r, x⟩ := q
  let E : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(c * (s - t₀))))
  let a : ℕ → ℝ × X → ℝ≥0∞ := fun n q' => E q'.1 * chain ρ w t₀ g m n q'
  have hEm : Measurable E := by fun_prop
  have hsol : ∀ q', sol ρ w t₀ g c m q' = ∑' n, a n q' := fun q' => ENNReal.tsum_mul_left.symm
  have ham : ∀ n, Measurable (a n) := fun n =>
    (hEm.comp measurable_fst).mul (measurable_chain ρ w t₀ g hρ.measurable hw hg.measurable m n)
  have hy : ∀ s n, Measurable fun y : X => ρ (r - s) x y * a n (s, y) := fun s n =>
    (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (r - s, x, y))).mul
      ((ham n).comp (by fun_prop : Measurable fun y : X => (s, y)))
  have h2a : ∀ s, ∫⁻ y, ρ (r - s) x y * sol ρ w t₀ g c m (s, y) ∂lam
      = ∑' n, ∫⁻ y, ρ (r - s) x y * a n (s, y) ∂lam := by
    intro s
    rw [← lintegral_tsum fun n => (hy s n).aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [hsol, ← ENNReal.tsum_mul_left]
  have h2 : ∫⁻ s in Ioo t₀ r, ∫⁻ y, ρ (r - s) x y * sol ρ w t₀ g c m (s, y) ∂lam
      = ∑' n, ∫⁻ s in Ioo t₀ r, ∫⁻ y, ρ (r - s) x y * a n (s, y) ∂lam := by
    simp_rw [h2a]
    rw [lintegral_tsum]
    intro n
    refine Measurable.aemeasurable ?_
    exact Measurable.lintegral_prod_right' (f := fun u : ℝ × X => ρ (r - u.1) x u.2 * a n u)
      ((hρ.measurable.comp (by fun_prop : Measurable fun u : ℝ × X => (r - u.1, x, u.2))).mul
        (ham n))
  have h3 : ∫⁻ p, link ρ w t₀ (r, x) p * sol ρ w t₀ g c m (p.1, p.2.1) ∂m
      = ∑' n, ∫⁻ p, link ρ w t₀ (r, x) p * a n (p.1, p.2.1) ∂m := by
    simp_rw [hsol, ← ENNReal.tsum_mul_left]
    rw [lintegral_tsum]
    intro n
    exact (((measurable_link ρ w t₀ hρ.measurable hw).comp
      (measurable_const.prodMk measurable_id)).mul ((ham n).comp
        (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))).aemeasurable
  change sol ρ w t₀ g c m (r, x) + ENNReal.ofReal c * ∫⁻ s in Ioo t₀ r,
    ∫⁻ y, ρ (r - s) x y * sol ρ w t₀ g c m (s, y) ∂lam = _
  rw [h2, h3, hsol, ← ENNReal.tsum_mul_left, ← tsum_add,
    tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · have i0 : ∀ s ∈ Ioo t₀ r, ∫⁻ y, ρ (r - s) x y * a 0 (s, y) ∂lam = E s * g (r, x) := by
      intro s hs
      have e : ∀ y, ρ (r - s) x y * a 0 (s, y) = E s * (ρ (r - s) x y * g (s, y)) :=
        fun y => by simp only [a, chain]; ring
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg.lintegral_eq s r x hs.1 hs.2]
    rw [setLIntegral_congr_fun measurableSet_Ioo i0, lintegral_mul_const _ hEm, ← mul_assoc,
      lintegral_Ioo_exp t₀ hc hq]
    have hle : Real.exp (-(c * (r - t₀))) ≤ Real.exp (-(c * (t₀ - t₀))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hc))
    simp only [a, chain, E]
    rw [← add_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hle)]
    simp
  · exact tsum_congr fun n => mild_succ ρ w t₀ g hρ hw hg.measurable m hc n (r, x)

/-! ### Comparison of two weights -/

omit [MeasurableSpace X] in
lemma link_mono {w₁ w₂ : ℝ → ℝ≥0∞} (h : w₁ ≤ w₂) (q : ℝ × X) (p : Atom X) :
    link ρ w₁ t₀ q p ≤ link ρ w₂ t₀ q p := by
  unfold link
  split_ifs
  · exact mul_le_mul' (h _) le_rfl
  · exact le_rfl

lemma chain_mono {w₁ w₂ : ℝ → ℝ≥0∞} (h : w₁ ≤ w₂) (m : Measure (Atom X)) (n : ℕ) (q : ℝ × X) :
    chain ρ w₁ t₀ g m n q ≤ chain ρ w₂ t₀ g m n q := by
  induction n generalizing q with
  | zero => exact le_rfl
  | succ n ih => exact lintegral_mono fun p => mul_le_mul' (link_mono ρ t₀ h q p) (ih _)

/-- If `w₁ ≤ w₂`, then `sol w₂ c₂ ≥ e^{-(c₂ - c₁)(r - t₀)} sol w₁ c₁`. -/
lemma sol_ge {w₁ w₂ : ℝ → ℝ≥0∞} (h : w₁ ≤ w₂) (c₁ c₂ : ℝ) (m : Measure (Atom X)) (q : ℝ × X) :
    ENNReal.ofReal (Real.exp (-((c₂ - c₁) * (q.1 - t₀)))) * sol ρ w₁ t₀ g c₁ m q
      ≤ sol ρ w₂ t₀ g c₂ m q := by
  unfold sol
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have e : -((c₂ - c₁) * (q.1 - t₀)) + -(c₁ * (q.1 - t₀)) = -(c₂ * (q.1 - t₀)) := by ring
  rw [e]
  exact mul_le_mul' le_rfl (tsum_le_tsum fun n => chain_mono ρ t₀ g h m n q)

/-- **Comparison in `L¹`.** If `w₁ ≤ w₂`, `∫ w₁ dν = c₁` and `∫ w₂ dν = c₂`, then
`E|sol w₂ c₂ - sol w₁ c₁| ≤ 2 (1 - e^{-(c₂ - c₁)(r - t₀)}) g(r,x)`.
The absolute value is written as the sum of the two truncated differences. -/
theorem lintegral_sol_sub_le [SFinite lam] [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) {w₁ w₂ : ℝ → ℝ≥0∞} (hw₁ : Measurable w₁)
    (hw₂ : Measurable w₂) (h : w₁ ≤ w₂) (hg : IsHarmonic ρ lam t₀ g) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hC₁ : ∫⁻ z, w₁ z ∂ν = ENNReal.ofReal c₁)
    (hC₂ : ∫⁻ z, w₂ z ∂ν = ENNReal.ofReal c₂) (q : ℝ × X) (hq : t₀ ≤ q.1) (hgq : g q ≠ ∞) :
    ∫⁻ ω, ((sol ρ w₂ t₀ g c₂ (N ω) q - sol ρ w₁ t₀ g c₁ (N ω) q)
        + (sol ρ w₁ t₀ g c₁ (N ω) q - sol ρ w₂ t₀ g c₂ (N ω) q)) ∂P
      ≤ 2 * ENNReal.ofReal (1 - Real.exp (-((c₂ - c₁) * (q.1 - t₀)))) * g q := by
  set θ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((c₂ - c₁) * (q.1 - t₀)))) with hθ
  have hθ1 : θ ≤ 1 := by
    rw [hθ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hq))))
  have h1θ : ENNReal.ofReal (1 - Real.exp (-((c₂ - c₁) * (q.1 - t₀)))) = 1 - θ := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hm₁ : Measurable fun ω : Ω => sol ρ w₁ t₀ g c₁ (N ω) q := by
    have h' := (measurable_sol_kernel ρ w₁ t₀ g hρ.measurable hw₁ hg.measurable c₁ N).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h'
  have hI₁ : ∫⁻ ω, sol ρ w₁ t₀ g c₁ (N ω) q ∂P = g q :=
    lintegral_sol ρ w₁ t₀ g hM hρ hw₁ hg hc₁ hC₁ q hq
  have hI₂ : ∫⁻ ω, sol ρ w₂ t₀ g c₂ (N ω) q ∂P = g q :=
    lintegral_sol ρ w₂ t₀ g hM hρ hw₂ hg (hc₁.trans hc) hC₂ q hq
  have hge : ∀ ω, θ * sol ρ w₁ t₀ g c₁ (N ω) q ≤ sol ρ w₂ t₀ g c₂ (N ω) q :=
    fun ω => sol_ge ρ t₀ g h c₁ c₂ (N ω) q
  have hfin : ∫⁻ ω, θ * sol ρ w₁ t₀ g c₁ (N ω) q ∂P ≠ ∞ := by
    rw [lintegral_const_mul _ hm₁, hI₁]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgq
  calc ∫⁻ ω, ((sol ρ w₂ t₀ g c₂ (N ω) q - sol ρ w₁ t₀ g c₁ (N ω) q)
          + (sol ρ w₁ t₀ g c₁ (N ω) q - sol ρ w₂ t₀ g c₂ (N ω) q)) ∂P
      ≤ ∫⁻ ω, ((sol ρ w₂ t₀ g c₂ (N ω) q - θ * sol ρ w₁ t₀ g c₁ (N ω) q)
          + (1 - θ) * sol ρ w₁ t₀ g c₁ (N ω) q) ∂P := by
        refine lintegral_mono fun ω => add_le_add ?_ ?_
        · refine tsub_le_tsub_left ?_ _
          calc θ * sol ρ w₁ t₀ g c₁ (N ω) q ≤ 1 * sol ρ w₁ t₀ g c₁ (N ω) q :=
                mul_le_mul' hθ1 le_rfl
            _ = sol ρ w₁ t₀ g c₁ (N ω) q := one_mul _
        · refine (tsub_le_tsub_left (hge ω) _).trans ?_
          rw [tsub_le_iff_right, ← add_mul, tsub_add_cancel_of_le hθ1, one_mul]
    _ = (g q - θ * g q) + (1 - θ) * g q := by
        rw [lintegral_add_right _ (hm₁.const_mul _),
          lintegral_sub (hm₁.const_mul θ) hfin (ae_of_all _ hge),
          lintegral_const_mul _ hm₁, lintegral_const_mul _ hm₁, hI₁, hI₂]
    _ ≤ 2 * ENNReal.ofReal (1 - Real.exp (-((c₂ - c₁) * (q.1 - t₀)))) * g q := by
        have e : (1 - θ) * g q = g q - θ * g q := by
          rw [ENNReal.sub_mul (fun _ _ => hgq), one_mul]
        rw [h1θ, mul_assoc, e, two_mul]

end StablePAM

#print axioms StablePAM.lintegral_sol
#print axioms StablePAM.sol_mild
#print axioms StablePAM.lintegral_sol_sub_le
