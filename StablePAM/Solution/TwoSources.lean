/-
Integrating out an independent family of atoms.

Let `m₁` be a fixed s-finite configuration and let `N₂` be a random measure that satisfies the
Mecke equation with intensity `ds λ(dy) ν₂(dz)`, with `∫ w dν₂ = c₂`.  Then

    E[ sol (c₁ + c₂) (m₁ + N₂) (r, x) ] = sol c₁ m₁ (r, x)       (`lintegral_sol_add`).

This is the martingale property of the cut-off solutions in the cut-off level: adding an
independent band of marks, with its compensator, does not change the conditional mean.
The proof counts the chains of `m₁ + N₂` with `k` atoms of `m₁` and `j` atoms of `N₂`
(`chain₂`); their mean is `c₂^j (r - t₀)^j / j!` times the sum over the chains of `m₁` with
`k` atoms (`lintegral_chain₂`).
-/
import StablePAM.Solution.Cutoff

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

/-- Induction on two indices, in the order used by `chain₂`. -/
theorem nat_two_induction {motive : ℕ → ℕ → Prop} (h00 : motive 0 0)
    (hk0 : ∀ k, motive k 0 → motive (k + 1) 0) (h0j : ∀ j, motive 0 j → motive 0 (j + 1))
    (hkj : ∀ k j, motive k (j + 1) → motive (k + 1) j → motive (k + 1) (j + 1)) :
    ∀ k j, motive k j := by
  intro k
  induction k with
  | zero =>
    intro j
    induction j with
    | zero => exact h00
    | succ j ih => exact h0j j ih
  | succ k ihk =>
    intro j
    induction j with
    | zero => exact hk0 k (ihk 0)
    | succ j ihj => exact hkj k j (ihk (j + 1)) ihj

variable {X : Type*} [MeasurableSpace X]
variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)

/-- The sum over the chains with `k` atoms of `m₁` and `j` atoms of `m₂`, by recursion on the
last atom. -/
noncomputable def chain₂ (m₁ m₂ : Measure (Atom X)) : ℕ → ℕ → ℝ × X → ℝ≥0∞
  | 0, 0 => g
  | k + 1, 0 => fun q => ∫⁻ p, link ρ w t₀ q p * chain₂ m₁ m₂ k 0 (p.1, p.2.1) ∂m₁
  | 0, j + 1 => fun q => ∫⁻ p, link ρ w t₀ q p * chain₂ m₁ m₂ 0 j (p.1, p.2.1) ∂m₂
  | k + 1, j + 1 => fun q =>
      ∫⁻ p, link ρ w t₀ q p * chain₂ m₁ m₂ k (j + 1) (p.1, p.2.1) ∂m₁
        + ∫⁻ p, link ρ w t₀ q p * chain₂ m₁ m₂ (k + 1) j (p.1, p.2.1) ∂m₂

lemma chain₂_zero_zero (m₁ m₂ : Measure (Atom X)) : chain₂ ρ w t₀ g m₁ m₂ 0 0 = g := by
  rw [chain₂]

lemma chain₂_succ_zero (m₁ m₂ : Measure (Atom X)) (k : ℕ) (q : ℝ × X) :
    chain₂ ρ w t₀ g m₁ m₂ (k + 1) 0 q
      = ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ k 0 (p.1, p.2.1) ∂m₁ := by
  rw [chain₂]

lemma chain₂_zero_succ (m₁ m₂ : Measure (Atom X)) (j : ℕ) (q : ℝ × X) :
    chain₂ ρ w t₀ g m₁ m₂ 0 (j + 1) q
      = ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ 0 j (p.1, p.2.1) ∂m₂ := by
  rw [chain₂]

lemma chain₂_succ_succ (m₁ m₂ : Measure (Atom X)) (k j : ℕ) (q : ℝ × X) :
    chain₂ ρ w t₀ g m₁ m₂ (k + 1) (j + 1) q
      = ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ k (j + 1) (p.1, p.2.1) ∂m₁
        + ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ (k + 1) j (p.1, p.2.1) ∂m₂ := by
  rw [chain₂]

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_chain₂_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m₁ : Measure (Atom X)) [SFinite m₁]
    (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] (k j : ℕ) :
    Measurable fun u : (ℝ × X) × Ω => chain₂ ρ w t₀ g m₁ (N u.2) k j u.1 := by
  have hl : Measurable fun v : ((ℝ × X) × Ω) × Atom X => link ρ w t₀ v.1.1 v.2 :=
    (measurable_link ρ w t₀ hρ hw).comp
      (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => (v.1.1, v.2))
  have hpos : Measurable fun v : ((ℝ × X) × Ω) × Atom X => ((v.2.1, v.2.2.1), v.1.2) := by
    fun_prop
  -- the two integral operators preserve measurability
  have h₁ : ∀ f : ℝ × X → Ω → ℝ≥0∞, (Measurable fun u : (ℝ × X) × Ω => f u.1 u.2) →
      Measurable fun u : (ℝ × X) × Ω => ∫⁻ p, link ρ w t₀ u.1 p * f (p.1, p.2.1) u.2 ∂m₁ := by
    intro f hf
    exact Measurable.lintegral_prod_right'
      (f := fun v : ((ℝ × X) × Ω) × Atom X => link ρ w t₀ v.1.1 v.2 * f (v.2.1, v.2.2.1) v.1.2)
      (hl.mul (hf.comp hpos))
  have h₂ : ∀ f : ℝ × X → Ω → ℝ≥0∞, (Measurable fun u : (ℝ × X) × Ω => f u.1 u.2) →
      Measurable fun u : (ℝ × X) × Ω =>
        ∫⁻ p, link ρ w t₀ u.1 p * f (p.1, p.2.1) u.2 ∂(N u.2) := by
    intro f hf
    have h := Measurable.lintegral_kernel_prod_right' (κ := N.comap Prod.snd measurable_snd)
      (f := fun v : ((ℝ × X) × Ω) × Atom X => link ρ w t₀ v.1.1 v.2 * f (v.2.1, v.2.2.1) v.1.2)
      (hl.mul (hf.comp hpos))
    simpa only [Kernel.comap_apply] using h
  refine nat_two_induction
    (motive := fun k j => Measurable fun u : (ℝ × X) × Ω => chain₂ ρ w t₀ g m₁ (N u.2) k j u.1)
    ?_ ?_ ?_ ?_ k j
  · simp only [chain₂_zero_zero]
    exact hg.comp measurable_fst
  · intro k ih
    simp only [chain₂_succ_zero]
    exact h₁ (fun q ω => chain₂ ρ w t₀ g m₁ (N ω) k 0 q) ih
  · intro j ih
    simp only [chain₂_zero_succ]
    exact h₂ (fun q ω => chain₂ ρ w t₀ g m₁ (N ω) 0 j q) ih
  · intro k j ih1 ih2
    simp only [chain₂_succ_succ]
    exact (h₁ (fun q ω => chain₂ ρ w t₀ g m₁ (N ω) k (j + 1) q) ih1).add
      (h₂ (fun q ω => chain₂ ρ w t₀ g m₁ (N ω) (k + 1) j q) ih2)

/-- An atom of `m₂` at a time `≥ r` does not change `chain₂` at time `r`. -/
lemma chain₂_add_dirac [MeasurableSingletonClass X] (m₁ m₂ : Measure (Atom X)) (p₀ : Atom X)
    (k j : ℕ) (q : ℝ × X) (h : q.1 ≤ p₀.1) :
    chain₂ ρ w t₀ g m₁ (m₂ + Measure.dirac p₀) k j q = chain₂ ρ w t₀ g m₁ m₂ k j q := by
  have key : ∀ (f f' : ℝ × X → ℝ≥0∞) (m : Measure (Atom X)) (q : ℝ × X), q.1 ≤ p₀.1 →
      (∀ q' : ℝ × X, q'.1 ≤ p₀.1 → f q' = f' q') →
      ∫⁻ p, link ρ w t₀ q p * f (p.1, p.2.1) ∂m = ∫⁻ p, link ρ w t₀ q p * f' (p.1, p.2.1) ∂m := by
    intro f f' m q hq hff
    refine lintegral_congr fun p => ?_
    by_cases hp : t₀ < p.1 ∧ p.1 < q.1
    · rw [hff (p.1, p.2.1) (hp.2.le.trans hq)]
    · rw [show link ρ w t₀ q p = 0 from ite_eq_right hp, zero_mul, zero_mul]
  have h0 : ∀ q : ℝ × X, q.1 ≤ p₀.1 → link ρ w t₀ q p₀ = 0 := fun q hq =>
    ite_eq_right fun hc => (not_lt.mpr hq) hc.2
  refine nat_two_induction
    (motive := fun k j => ∀ q : ℝ × X, q.1 ≤ p₀.1 →
      chain₂ ρ w t₀ g m₁ (m₂ + Measure.dirac p₀) k j q = chain₂ ρ w t₀ g m₁ m₂ k j q)
    ?_ ?_ ?_ ?_ k j q h
  · intro q _
    simp only [chain₂_zero_zero]
  · intro k ih q hq
    simp only [chain₂_succ_zero]
    exact key _ _ m₁ q hq ih
  · intro j ih q hq
    simp only [chain₂_zero_succ]
    rw [lintegral_add_measure, lintegral_dirac, h0 q hq, zero_mul, add_zero]
    exact key _ _ m₂ q hq ih
  · intro k j ih1 ih2 q hq
    simp only [chain₂_succ_succ]
    rw [lintegral_add_measure, lintegral_dirac, h0 q hq, zero_mul, add_zero,
      key _ _ m₁ q hq ih1, key _ _ m₂ q hq ih2]

/-! ### Integration of a link through an intermediate time -/

/-- `linkThrough r x s (τ,η,ζ) = 1_{t₀<τ<s} w(ζ) ρ_{r-τ}(x,η)`. -/
noncomputable def linkThrough (r : ℝ) (x : X) (s : ℝ) (p : Atom X) : ℝ≥0∞ :=
  if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (r - p.1) x p.2.1 else 0

lemma measurable_linkThrough (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (r : ℝ) (x : X) :
    Measurable fun u : ℝ × Atom X => linkThrough ρ w t₀ r x u.1 u.2 := by
  unfold linkThrough
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
  · exact (hw.comp (by fun_prop : Measurable fun u : ℝ × Atom X => u.2.2.2)).mul
      (hρ.comp (by fun_prop : Measurable fun u : ℝ × Atom X => (r - u.2.1, x, u.2.2.1)))

variable {lam : Measure X}

/-- Chapman–Kolmogorov under the integral over the configuration. -/
lemma lintegral_rho_mul_lintegral_link [SFinite lam] (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (m : Measure (Atom X)) [SFinite m] {A : Atom X → ℝ≥0∞}
    (hA : Measurable A) {r s : ℝ} (hs : s < r) (x : X) :
    ∫⁻ y, ρ (r - s) x y * ∫⁻ p, link ρ w t₀ (s, y) p * A p ∂m ∂lam
      = ∫⁻ p, linkThrough ρ w t₀ r x s p * A p ∂m := by
  have hlink := measurable_link ρ w t₀ hρ.measurable hw
  have e1 : ∀ y, ρ (r - s) x y * ∫⁻ p, link ρ w t₀ (s, y) p * A p ∂m
      = ∫⁻ p, ρ (r - s) x y * (link ρ w t₀ (s, y) p * A p) ∂m := by
    intro y
    have hmp : Measurable fun p : Atom X => link ρ w t₀ (s, y) p * A p :=
      (hlink.comp (measurable_const.prodMk measurable_id)).mul hA
    rw [lintegral_const_mul _ hmp]
  simp_rw [e1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun p => ?_
    obtain ⟨τ, η, ζ⟩ := p
    have hmy : Measurable fun y : X => ρ (r - s) x y * link ρ w t₀ (s, y) (τ, η, ζ) :=
      (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (r - s, x, y))).mul
        (hlink.comp (by fun_prop : Measurable fun y : X => ((s, y), (τ, η, ζ))))
    have e2 : ∀ y, ρ (r - s) x y * (link ρ w t₀ (s, y) (τ, η, ζ) * A (τ, η, ζ))
        = (ρ (r - s) x y * link ρ w t₀ (s, y) (τ, η, ζ)) * A (τ, η, ζ) := fun y => by ring
    simp_rw [e2]
    rw [lintegral_mul_const _ hmy, lintegral_rho_mul_link ρ w t₀ hρ hs x τ η ζ]
    rfl
  · refine Measurable.aemeasurable ?_
    exact (hρ.measurable.comp
        (by fun_prop : Measurable fun u : X × Atom X => (r - s, x, u.1))).mul
      ((hlink.comp (by fun_prop : Measurable fun u : X × Atom X => ((s, u.1), u.2))).mul
        (hA.comp measurable_snd))

/-- Integration over the intermediate time. -/
lemma lintegral_Ioo_mul_linkThrough (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (m : Measure (Atom X)) [SFinite m] {A : Atom X → ℝ≥0∞}
    (hA : Measurable A) {G : ℝ → ℝ≥0∞} (hG : Measurable G) (r : ℝ) (x : X) :
    ∫⁻ s in Ioo t₀ r, G s * ∫⁻ p, linkThrough ρ w t₀ r x s p * A p ∂m
      = ∫⁻ p, link ρ w t₀ (r, x) p * ((∫⁻ s in Ioo p.1 r, G s) * A p) ∂m := by
  have hJm := measurable_linkThrough ρ w t₀ hρ hw r x
  have e1 : ∀ s, G s * ∫⁻ p, linkThrough ρ w t₀ r x s p * A p ∂m
      = ∫⁻ p, G s * (linkThrough ρ w t₀ r x s p * A p) ∂m := by
    intro s
    have hmp : Measurable fun p : Atom X => linkThrough ρ w t₀ r x s p * A p :=
      (hJm.comp (measurable_const.prodMk measurable_id)).mul hA
    rw [lintegral_const_mul _ hmp]
  simp_rw [e1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun p => ?_
    obtain ⟨τ, η, ζ⟩ := p
    by_cases h : t₀ < τ ∧ τ < r
    · rw [link_of_mem ρ w t₀ h]
      have e3 : ∀ s, (Ioo t₀ r).indicator
            (fun s => G s * (linkThrough ρ w t₀ r x s (τ, η, ζ) * A (τ, η, ζ))) s
          = (Ioo τ r).indicator (fun s => G s * (w ζ * ρ (r - τ) x η * A (τ, η, ζ))) s := by
        intro s
        by_cases hs : τ < s ∧ s < r
        · have hs' : s ∈ Ioo t₀ r := ⟨h.1.trans hs.1, hs.2⟩
          rw [indicator_of_mem hs', indicator_of_mem (show s ∈ Ioo τ r from hs)]
          simp only [linkThrough, h.1, hs.1, and_self, ite_true]
        · rw [indicator_of_notMem (show s ∉ Ioo τ r from hs)]
          by_cases hs' : s ∈ Ioo t₀ r
          · rw [indicator_of_mem hs']
            have hτs : ¬τ < s := fun hc => hs ⟨hc, hs'.2⟩
            simp only [linkThrough, hτs, and_false, ite_false, zero_mul, mul_zero]
          · rw [indicator_of_notMem hs']
      rw [← lintegral_indicator measurableSet_Ioo]
      simp_rw [e3]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hG]
      ring
    · rw [link_of_not_mem ρ w t₀ h, zero_mul]
      have h0 : ∀ s ∈ Ioo t₀ r,
          G s * (linkThrough ρ w t₀ r x s (τ, η, ζ) * A (τ, η, ζ)) = 0 := by
        intro s hs
        have hn : ¬(t₀ < τ ∧ τ < s) := fun hc => h ⟨hc.1, hc.2.trans hs.2⟩
        simp only [linkThrough, hn, ite_false, zero_mul, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo h0]
      simp
  · refine Measurable.aemeasurable ?_
    exact (hG.comp measurable_fst).mul (hJm.mul (hA.comp measurable_snd))

/-- Integration of a link against the intensity `ds λ(dy) ν(dz)`, when the integrand at the
atom is itself an integral of a link over the configuration `m`. -/
lemma lintegral_link_mul_lintegral_link [SFinite lam] {ν : Measure ℝ} [SFinite ν]
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (m : Measure (Atom X)) [SFinite m]
    {A : Atom X → ℝ≥0∞} (hA : Measurable A) {G : ℝ → ℝ≥0∞} (hG : Measurable G) (q : ℝ × X) :
    ∫⁻ p', link ρ w t₀ q p' * (G p'.1 * ∫⁻ p, link ρ w t₀ (p'.1, p'.2.1) p * A p ∂m)
        ∂((volume : Measure ℝ).prod (lam.prod ν))
      = (∫⁻ z, w z ∂ν) * ∫⁻ p, link ρ w t₀ q p * ((∫⁻ s in Ioo p.1 q.1, G s) * A p) ∂m := by
  obtain ⟨r, x⟩ := q
  have hlink := measurable_link ρ w t₀ hρ.measurable hw
  have hH : Measurable fun u : ℝ × X => ∫⁻ p, link ρ w t₀ u p * A p ∂m :=
    Measurable.lintegral_prod_right'
      (f := fun v : (ℝ × X) × Atom X => link ρ w t₀ v.1 v.2 * A v.2)
      (hlink.mul (hA.comp measurable_snd))
  have hmeas : Measurable fun p' : Atom X => link ρ w t₀ (r, x) p'
      * (G p'.1 * ∫⁻ p, link ρ w t₀ (p'.1, p'.2.1) p * A p ∂m) :=
    (hlink.comp (measurable_const.prodMk measurable_id)).mul
      ((hG.comp measurable_fst).mul
        (hH.comp (by fun_prop : Measurable fun p' : Atom X => (p'.1, p'.2.1))))
  have hT : Measurable fun s : ℝ => ∫⁻ p, linkThrough ρ w t₀ r x s p * A p ∂m :=
    Measurable.lintegral_prod_right'
      (f := fun v : ℝ × Atom X => linkThrough ρ w t₀ r x v.1 v.2 * A v.2)
      ((measurable_linkThrough ρ w t₀ hρ.measurable hw r x).mul (hA.comp measurable_snd))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have key : ∀ s, ∫⁻ yz : X × ℝ, link ρ w t₀ (r, x) (s, yz)
        * (G s * ∫⁻ p, link ρ w t₀ (s, yz.1) p * A p ∂m) ∂(lam.prod ν)
      = (Ioo t₀ r).indicator
          (fun s => (∫⁻ z, w z ∂ν) * (G s * ∫⁻ p, linkThrough ρ w t₀ r x s p * A p ∂m)) s := by
    intro s
    have hsec : Measurable fun yz : X × ℝ => link ρ w t₀ (r, x) (s, yz)
        * (G s * ∫⁻ p, link ρ w t₀ (s, yz.1) p * A p ∂m) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hsec.aemeasurable]
    by_cases hs : t₀ < s ∧ s < r
    · simp only [link_of_mem ρ w t₀ hs]
      have h1 : ∀ y, ∫⁻ z, w z * ρ (r - s) x y
            * (G s * ∫⁻ p, link ρ w t₀ (s, y) p * A p ∂m) ∂ν
          = (∫⁻ z, w z ∂ν)
            * (G s * (ρ (r - s) x y * ∫⁻ p, link ρ w t₀ (s, y) p * A p ∂m)) := by
        intro y
        rw [← lintegral_mul_const _ hw]
        exact lintegral_congr fun z => by ring
      have hy : Measurable fun y : X =>
          ρ (r - s) x y * ∫⁻ p, link ρ w t₀ (s, y) p * A p ∂m :=
        (hρ.measurable.comp (by fun_prop : Measurable fun y : X => (r - s, x, y))).mul
          (hH.comp (by fun_prop : Measurable fun y : X => (s, y)))
      simp_rw [h1]
      rw [lintegral_const_mul _ (hy.const_mul _), lintegral_const_mul _ hy,
        lintegral_rho_mul_lintegral_link ρ w t₀ hρ hw m hA hs.2 x,
        indicator_of_mem (show s ∈ Ioo t₀ r from hs)]
    · simp only [link_of_not_mem ρ w t₀ hs, zero_mul, lintegral_zero,
        indicator_of_notMem (show s ∉ Ioo t₀ r from hs)]
  have hGT : Measurable fun s : ℝ => G s * ∫⁻ p, linkThrough ρ w t₀ r x s p * A p ∂m :=
    hG.mul hT
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hGT,
    lintegral_Ioo_mul_linkThrough ρ w t₀ hρ.measurable hw m hA hG r x]

/-- `∫_τ^r (s - t₀)^j / j! ds = ((r - t₀)^{j+1} - (τ - t₀)^{j+1}) / (j+1)!` for `t₀ ≤ τ ≤ r`. -/
lemma lintegral_Ioo_pow_sub {τ r : ℝ} (hτ : t₀ ≤ τ) (hτr : τ ≤ r) (j : ℕ) :
    ∫⁻ s in Ioo τ r, ENNReal.ofReal (max (s - t₀) 0 ^ j / j.factorial)
      = ENNReal.ofReal (((r - t₀) ^ (j + 1) - (τ - t₀) ^ (j + 1)) / (j + 1).factorial) := by
  have hint : IntervalIntegrable (fun s : ℝ => (s - t₀) ^ j / j.factorial) volume τ r :=
    (by fun_prop : Continuous fun s : ℝ => (s - t₀) ^ j / j.factorial).intervalIntegrable _ _
  have h1 : ∫⁻ s in Ioo τ r, ENNReal.ofReal (max (s - t₀) 0 ^ j / j.factorial)
      = ∫⁻ s in Ioo τ r, ENNReal.ofReal ((s - t₀) ^ j / j.factorial) :=
    setLIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [max_eq_left (sub_nonneg.mpr (hτ.trans hs.1.le))]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs =>
        div_nonneg (pow_nonneg (sub_nonneg.mpr (hτ.trans hs.1.le)) j) (Nat.cast_nonneg _))),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτr]
  congr 1
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun u => u ^ j) t₀, integral_pow,
    Nat.factorial_succ]
  push_cast
  field_simp

/-! ### The mean of `chain₂` -/

/-- **Mean of the chains with `k` atoms of `m₁` and `j` atoms of `N`.**
`E[chain₂ k j (r,x)] = (∫ w dν)^j (r - t₀)^j / j! · chain_k(m₁)(r,x)`. -/
theorem lintegral_chain₂ [SFinite lam] {ν : Measure ℝ} [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (m₁ : Measure (Atom X)) [SFinite m₁] (k j : ℕ) (q : ℝ × X) :
    ∫⁻ ω, chain₂ ρ w t₀ g m₁ (N ω) k j q ∂P
      = (∫⁻ z, w z ∂ν) ^ j * ENNReal.ofReal (max (q.1 - t₀) 0 ^ j / j.factorial)
        * chain ρ w t₀ g m₁ k q := by
  set C : ℝ≥0∞ := ∫⁻ z, w z ∂ν with hC
  have hlink := measurable_link ρ w t₀ hρ.measurable hw
  have hker : ∀ k j, Measurable fun u : (ℝ × X) × Ω => chain₂ ρ w t₀ g m₁ (N u.2) k j u.1 :=
    measurable_chain₂_kernel ρ w t₀ g hρ.measurable hw hg.measurable m₁ N
  have hjoint : ∀ k j, Measurable fun u : Atom X × Ω =>
      chain₂ ρ w t₀ g m₁ (N u.2) k j (u.1.1, u.1.2.1) := by
    intro k j
    have h := (hker k j).comp
      (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
    exact h
  have hω : ∀ k j (q' : ℝ × X), Measurable fun ω : Ω => chain₂ ρ w t₀ g m₁ (N ω) k j q' := by
    intro k j q'
    have h := (hker k j).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q', ω))
    exact h
  have hchain : ∀ k, Measurable (chain ρ w t₀ g m₁ k) :=
    measurable_chain ρ w t₀ g hρ.measurable hw hg.measurable m₁
  -- Tonelli for the atoms of `m₁`
  have T1 : ∀ (k j : ℕ) (F : ℝ × X → ℝ≥0∞) (q : ℝ × X),
      (∀ q', ∫⁻ ω, chain₂ ρ w t₀ g m₁ (N ω) k j q' ∂P = F q') →
      ∫⁻ ω, ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ (N ω) k j (p.1, p.2.1) ∂m₁ ∂P
        = ∫⁻ p, link ρ w t₀ q p * F (p.1, p.2.1) ∂m₁ := by
    intro k j F q hF
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      rw [lintegral_const_mul _ (hω k j _), hF]
    · refine Measurable.aemeasurable ?_
      exact (hlink.comp (by fun_prop : Measurable fun u : Ω × Atom X => (q, u.2))).mul
        ((hjoint k j).comp measurable_swap)
  -- Mecke for the atoms of `N`
  have T2 : ∀ (k j : ℕ) (F : ℝ × X → ℝ≥0∞) (q : ℝ × X),
      (∀ q', ∫⁻ ω, chain₂ ρ w t₀ g m₁ (N ω) k j q' ∂P = F q') →
      ∫⁻ ω, ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ (N ω) k j (p.1, p.2.1) ∂(N ω) ∂P
        = ∫⁻ p, link ρ w t₀ q p * F (p.1, p.2.1)
            ∂((volume : Measure ℝ).prod (lam.prod ν)) := by
    intro k j F q hF
    have hF1 : Measurable fun u : Atom X × Ω =>
        link ρ w t₀ q u.1 * chain₂ ρ w t₀ g m₁ (N u.2) k j (u.1.1, u.1.2.1) :=
      (hlink.comp (by fun_prop : Measurable fun u : Atom X × Ω => (q, u.1))).mul (hjoint k j)
    have hF2 : Measurable fun u : Atom X × Ω => link ρ w t₀ q u.1
        * chain₂ ρ w t₀ g m₁ (N u.2 + Measure.dirac u.1) k j (u.1.1, u.1.2.1) := by
      have e : (fun u : Atom X × Ω => link ρ w t₀ q u.1
            * chain₂ ρ w t₀ g m₁ (N u.2 + Measure.dirac u.1) k j (u.1.1, u.1.2.1))
          = fun u => link ρ w t₀ q u.1 * chain₂ ρ w t₀ g m₁ (N u.2) k j (u.1.1, u.1.2.1) := by
        funext u
        rw [chain₂_add_dirac ρ w t₀ g m₁ (N u.2) u.1 k j (u.1.1, u.1.2.1) le_rfl]
      rw [e]
      exact hF1
    refine (hM.mecke (fun p m => link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m k j (p.1, p.2.1))
      hF1 hF2).trans ?_
    refine lintegral_congr fun p => ?_
    simp_rw [chain₂_add_dirac ρ w t₀ g m₁ _ p k j (p.1, p.2.1) le_rfl]
    rw [lintegral_const_mul _ (hω k j _), hF]
  refine nat_two_induction
    (motive := fun k j => ∀ q : ℝ × X, ∫⁻ ω, chain₂ ρ w t₀ g m₁ (N ω) k j q ∂P
      = C ^ j * ENNReal.ofReal (max (q.1 - t₀) 0 ^ j / j.factorial) * chain ρ w t₀ g m₁ k q)
    ?_ ?_ ?_ ?_ k j q
  · intro q
    simp [chain₂_zero_zero, chain]
  · intro k ih q
    simp only [chain₂_succ_zero]
    rw [T1 k 0 _ q ih]
    simp [chain]
  · intro j ih q
    simp only [chain₂_zero_succ]
    rw [T2 0 j _ q ih]
    simp only [chain]
    rw [lintegral_link_mul ρ w t₀ g hρ hw hg q
      (G := fun s => C ^ j * ENNReal.ofReal (max (s - t₀) 0 ^ j / j.factorial)) (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_Ioo_pow, pow_succ]
    ring
  · intro k j ih1 ih2 q
    obtain ⟨r, x⟩ := q
    simp only [chain₂_succ_succ]
    have hm1 : Measurable fun ω : Ω => ∫⁻ p, link ρ w t₀ (r, x) p
        * chain₂ ρ w t₀ g m₁ (N ω) k (j + 1) (p.1, p.2.1) ∂m₁ :=
      Measurable.lintegral_prod_right'
        (f := fun v : Ω × Atom X => link ρ w t₀ (r, x) v.2
          * chain₂ ρ w t₀ g m₁ (N v.1) k (j + 1) (v.2.1, v.2.2.1))
        ((hlink.comp (by fun_prop : Measurable fun v : Ω × Atom X => ((r, x), v.2))).mul
          ((hjoint k (j + 1)).comp measurable_swap))
    rw [lintegral_add_left hm1, T1 k (j + 1) _ (r, x) ih1, T2 (k + 1) j _ (r, x) ih2]
    have hA : Measurable fun p : Atom X => chain ρ w t₀ g m₁ k (p.1, p.2.1) :=
      (hchain k).comp (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))
    have hG : Measurable fun s : ℝ =>
        C ^ j * ENNReal.ofReal (max (s - t₀) 0 ^ j / j.factorial) := by fun_prop
    have hL : Measurable fun p : Atom X => link ρ w t₀ (r, x) p :=
      hlink.comp (measurable_const.prodMk measurable_id)
    have e2 : ∫⁻ p', link ρ w t₀ (r, x) p'
          * (C ^ j * ENNReal.ofReal (max (p'.1 - t₀) 0 ^ j / j.factorial)
            * chain ρ w t₀ g m₁ (k + 1) (p'.1, p'.2.1))
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        = C * ∫⁻ p, link ρ w t₀ (r, x) p
          * ((∫⁻ s in Ioo p.1 r, C ^ j * ENNReal.ofReal (max (s - t₀) 0 ^ j / j.factorial))
            * chain ρ w t₀ g m₁ k (p.1, p.2.1)) ∂m₁ :=
      lintegral_link_mul_lintegral_link ρ w t₀ hρ hw m₁ hA hG (r, x)
    have e3 : ∀ p : Atom X, link ρ w t₀ (r, x) p
          * ((∫⁻ s in Ioo p.1 r, C ^ j * ENNReal.ofReal (max (s - t₀) 0 ^ j / j.factorial))
            * chain ρ w t₀ g m₁ k (p.1, p.2.1))
        = link ρ w t₀ (r, x) p * (C ^ j * ENNReal.ofReal (((r - t₀) ^ (j + 1)
            - max (p.1 - t₀) 0 ^ (j + 1)) / (j + 1).factorial)
            * chain ρ w t₀ g m₁ k (p.1, p.2.1)) := by
      intro p
      obtain ⟨τ, η, ζ⟩ := p
      by_cases h : t₀ < τ ∧ τ < r
      · rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_pow_sub t₀ h.1.le h.2.le,
          max_eq_left (sub_nonneg.mpr h.1.le)]
      · rw [link_of_not_mem ρ w t₀ h, zero_mul, zero_mul]
    rw [e2]
    simp_rw [e3]
    have hmA : Measurable fun p : Atom X => link ρ w t₀ (r, x) p
        * (C ^ (j + 1) * ENNReal.ofReal (max (p.1 - t₀) 0 ^ (j + 1) / (j + 1).factorial)
          * chain ρ w t₀ g m₁ k (p.1, p.2.1)) :=
      hL.mul ((by fun_prop : Measurable fun p : Atom X =>
        C ^ (j + 1) * ENNReal.ofReal (max (p.1 - t₀) 0 ^ (j + 1) / (j + 1).factorial)).mul hA)
    have hmB : Measurable fun p : Atom X => link ρ w t₀ (r, x) p
        * (C ^ j * ENNReal.ofReal (((r - t₀) ^ (j + 1) - max (p.1 - t₀) 0 ^ (j + 1))
            / (j + 1).factorial) * chain ρ w t₀ g m₁ k (p.1, p.2.1)) :=
      hL.mul ((by fun_prop : Measurable fun p : Atom X =>
        C ^ j * ENNReal.ofReal (((r - t₀) ^ (j + 1) - max (p.1 - t₀) 0 ^ (j + 1))
            / (j + 1).factorial)).mul hA)
    have hmC : Measurable fun p : Atom X =>
        link ρ w t₀ (r, x) p * chain ρ w t₀ g m₁ k (p.1, p.2.1) := hL.mul hA
    have hR : C ^ (j + 1) * ENNReal.ofReal (max (r - t₀) 0 ^ (j + 1) / (j + 1).factorial)
          * chain ρ w t₀ g m₁ (k + 1) (r, x)
        = ∫⁻ p, C ^ (j + 1) * ENNReal.ofReal (max (r - t₀) 0 ^ (j + 1) / (j + 1).factorial)
          * (link ρ w t₀ (r, x) p * chain ρ w t₀ g m₁ k (p.1, p.2.1)) ∂m₁ := by
      simp only [chain]
      rw [lintegral_const_mul _ hmC]
    rw [← lintegral_const_mul _ hmB, ← lintegral_add_left hmA]
    refine Eq.trans ?_ hR.symm
    refine lintegral_congr fun p => ?_
    obtain ⟨τ, η, ζ⟩ := p
    by_cases h : t₀ < τ ∧ τ < r
    · have h1 : (0 : ℝ) ≤ τ - t₀ := sub_nonneg.mpr h.1.le
      have h2 : (0 : ℝ) ≤ r - t₀ := sub_nonneg.mpr (h.1.trans h.2).le
      have h3 : (τ - t₀) ^ (j + 1) ≤ (r - t₀) ^ (j + 1) :=
        pow_le_pow_left₀ h1 (sub_le_sub_right h.2.le t₀) _
      have hadd : ENNReal.ofReal ((τ - t₀) ^ (j + 1) / (j + 1).factorial)
            + ENNReal.ofReal (((r - t₀) ^ (j + 1) - (τ - t₀) ^ (j + 1)) / (j + 1).factorial)
          = ENNReal.ofReal ((r - t₀) ^ (j + 1) / (j + 1).factorial) := by
        rw [← ENNReal.ofReal_add (div_nonneg (pow_nonneg h1 _) (Nat.cast_nonneg _))
          (div_nonneg (sub_nonneg.mpr h3) (Nat.cast_nonneg _))]
        congr 1
        ring
      simp only [max_eq_left h1, max_eq_left h2]
      rw [← hadd, pow_succ]
      ring
    · simp [link_of_not_mem ρ w t₀ h]

/-! ### The chains of `m₁ + m₂` -/

lemma measurable_chain₂ (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m₁ m₂ : Measure (Atom X)) [SFinite m₁] [SFinite m₂]
    (k j : ℕ) : Measurable (chain₂ ρ w t₀ g m₁ m₂ k j) := by
  have h := (measurable_chain₂_kernel ρ w t₀ g hρ hw hg m₁ (Kernel.const Unit m₂) k j).comp
    (measurable_id.prodMk measurable_const : Measurable fun q : ℝ × X => (q, ()))
  simp only [Kernel.const_apply] at h
  exact h

/-- A chain of `m₁ + m₂` with `n` atoms has `k` atoms of `m₁` and `j` atoms of `m₂`, with
`k + j = n`. -/
lemma chain_add (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (m₁ m₂ : Measure (Atom X)) [SFinite m₁] [SFinite m₂] (n : ℕ)
    (q : ℝ × X) :
    chain ρ w t₀ g (m₁ + m₂) n q
      = ∑ x ∈ Finset.antidiagonal n, chain₂ ρ w t₀ g m₁ m₂ x.1 x.2 q := by
  have hlink := measurable_link ρ w t₀ hρ hw
  induction n generalizing q with
  | zero => simp [chain, chain₂_zero_zero]
  | succ n ih =>
    have hm : ∀ x : ℕ × ℕ, Measurable fun p : Atom X =>
        link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ x.1 x.2 (p.1, p.2.1) := fun x =>
      (hlink.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_chain₂ ρ w t₀ g hρ hw hg m₁ m₂ x.1 x.2).comp
          (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
    simp only [chain]
    simp_rw [ih, Finset.mul_sum]
    rw [lintegral_add_measure, lintegral_finsetSum _ fun x _ => hm x,
      lintegral_finsetSum _ fun x _ => hm x]
    -- the two parts of `chain₂`
    let A : ℕ × ℕ → ℝ≥0∞ := fun x => match x with
      | (0, _) => 0
      | (k + 1, j) => ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ k j (p.1, p.2.1) ∂m₁
    let B : ℕ × ℕ → ℝ≥0∞ := fun x => match x with
      | (_, 0) => 0
      | (k, j + 1) => ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ k j (p.1, p.2.1) ∂m₂
    have hAB : ∀ x ∈ Finset.antidiagonal (n + 1),
        chain₂ ρ w t₀ g m₁ m₂ x.1 x.2 q = A x + B x := by
      rintro ⟨k, j⟩ hx
      rw [Finset.mem_antidiagonal] at hx
      cases k with
      | zero =>
        cases j with
        | zero => simp at hx
        | succ j => simp [A, B, chain₂_zero_succ]
      | succ k =>
        cases j with
        | zero => simp [A, B, chain₂_succ_zero]
        | succ j => simp [A, B, chain₂_succ_succ]
    have hA : ∑ x ∈ Finset.antidiagonal (n + 1), A x = ∑ x ∈ Finset.antidiagonal n,
        ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ x.1 x.2 (p.1, p.2.1) ∂m₁ := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [A]
    have hB : ∑ x ∈ Finset.antidiagonal (n + 1), B x = ∑ x ∈ Finset.antidiagonal n,
        ∫⁻ p, link ρ w t₀ q p * chain₂ ρ w t₀ g m₁ m₂ x.1 x.2 (p.1, p.2.1) ∂m₂ := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp [B]
    rw [Finset.sum_congr rfl hAB, Finset.sum_add_distrib, hA, hB]

/-- Summation over the antidiagonals. -/
lemma tsum_sum_antidiagonal (F : ℕ × ℕ → ℝ≥0∞) :
    ∑' n, ∑ x ∈ Finset.antidiagonal n, F x = ∑' k, ∑' j, F (k, j) := by
  rw [← tsum_prod' (f := F),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F,
    tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort]
  rfl

lemma tsum_chain_add (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m₁ m₂ : Measure (Atom X)) [SFinite m₁] [SFinite m₂]
    (q : ℝ × X) :
    ∑' n, chain ρ w t₀ g (m₁ + m₂) n q = ∑' k, ∑' j, chain₂ ρ w t₀ g m₁ m₂ k j q := by
  simp_rw [chain_add ρ w t₀ g hρ hw hg m₁ m₂]
  exact tsum_sum_antidiagonal fun x => chain₂ ρ w t₀ g m₁ m₂ x.1 x.2 q

/-- The exponential series in `[0, ∞]`. -/
lemma tsum_pow_mul_ofReal_div_factorial {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∑' n : ℕ, ENNReal.ofReal c ^ n * ENNReal.ofReal (d ^ n / n.factorial)
      = ENNReal.ofReal (Real.exp (c * d)) := by
  have hterm : ∀ n : ℕ, ENNReal.ofReal c ^ n * ENNReal.ofReal (d ^ n / n.factorial)
      = ENNReal.ofReal ((c * d) ^ n / n.factorial) := by
    intro n
    rw [← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (pow_nonneg hc n), mul_pow, mul_div_assoc]
  have hsum : HasSum (fun n : ℕ => (c * d) ^ n / n.factorial) (Real.exp (c * d)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * d)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (pow_nonneg (mul_nonneg hc hd) n) (Nat.cast_nonneg _)) hsum.summable,
    hsum.tsum_eq]

/-! ### Integrating out the atoms of `N` -/

/-- **Integrating out an independent family of atoms.** If `N` satisfies the Mecke equation
with intensity `ds λ(dy) ν(dz)` and `∫ w dν = c₂`, then, for every s-finite configuration `m₁`
and `r ≥ t₀`, `E[sol (c₁ + c₂) (m₁ + N) (r,x)] = sol c₁ m₁ (r,x)`. -/
theorem lintegral_sol_add [SFinite lam] {ν : Measure ℝ} [SFinite ν] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (m₁ : Measure (Atom X)) [SFinite m₁] (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c₂) (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (c₁ + c₂) (m₁ + N ω) q ∂P = sol ρ w t₀ g c₁ m₁ q := by
  have hd0 : 0 ≤ q.1 - t₀ := sub_nonneg.mpr hq
  have hω : ∀ k j, Measurable fun ω : Ω => chain₂ ρ w t₀ g m₁ (N ω) k j q := by
    intro k j
    have h := (measurable_chain₂_kernel ρ w t₀ g hρ.measurable hw hg.measurable m₁ N k j).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hsum : ∀ ω, ∑' n, chain ρ w t₀ g (m₁ + N ω) n q
      = ∑' k, ∑' j, chain₂ ρ w t₀ g m₁ (N ω) k j q := fun ω =>
    tsum_chain_add ρ w t₀ g hρ.measurable hw hg.measurable m₁ (N ω) q
  simp only [sol]
  simp_rw [hsum]
  rw [lintegral_const_mul _ (Measurable.tsum fun k => Measurable.tsum fun j => hω k j),
    lintegral_tsum fun k => (Measurable.tsum fun j => hω k j).aemeasurable]
  simp_rw [lintegral_tsum fun j => (hω _ j).aemeasurable,
    lintegral_chain₂ ρ w t₀ g hM hρ hw hg m₁, hC, max_eq_left hd0, ENNReal.tsum_mul_right,
    tsum_pow_mul_ofReal_div_factorial hc₂ hd0]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 3
  ring

end StablePAM

#print axioms StablePAM.lintegral_sol_add
