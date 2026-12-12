/-
The moment of order `1 + θ` of the solution when the configuration is split according to the
marks, with a random first configuration.

Let `N` be a random configuration, `A` a set of atoms and `T` a set of marks, with no atom of
`A` having its mark in `T`.  If the atoms of `N` with marks in `T` and times after `t₀` satisfy
the Mecke equation, with `∫_T w dν = cl` and `κ = ∫_T w^{1+θ} dν`, then

    E[sol (cs + cl) (N|_A + N|_T)(q)^{1+θ}] ≤ E[sup_K BK K (N|_A)(q)]

(`lintegral_sol_restrict_add_rpow_le`).  This is `Medium.lintegral_sol_add_rpow_le` with the
random first configuration `N|_A` in place of a fixed one.

The conditional Jensen and Hölder inequalities of the proof with a fixed first configuration
are replaced by `lintegral_mul_rpow_le_of_weighted_le`: if `E[W Y^{θ-1} X] ≤ E[W Y^{θ-1} Y]`
then `E[W X^θ] ≤ E[W Y^θ]`.  It follows from the pointwise inequality
`x^θ ≤ θ y^{θ-1} x + (1 - θ) y^θ` (`rpow_le_tangent`).
-/
import StablePAM.Moments.MarkSplit

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### A Jensen inequality from a weighted mean inequality -/

/-- `x^θ ≤ θ y^{θ-1} x + (1 - θ) y^θ` in `[0,∞]`, for `0 < θ < 1`. -/
lemma rpow_le_tangent (x y : ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    x ^ θ ≤ ENNReal.ofReal θ * (y ^ (θ - 1) * x) + ENNReal.ofReal (1 - θ) * y ^ θ := by
  have hθ : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr h0).ne'
  have hθ' : ENNReal.ofReal (1 - θ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  by_cases hy0 : y = 0
  · by_cases hx0 : x = 0
    · rw [hx0, ENNReal.zero_rpow_of_pos h0]
      exact zero_le
    · rw [hy0, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.top_mul hx0, ENNReal.mul_top hθ]
      exact le_add_right le_top
  by_cases hyt : y = ⊤
  · rw [hyt, ENNReal.top_rpow_of_pos h0, ENNReal.mul_top hθ']
    exact le_add_left le_top
  have e : x ^ θ = (y ^ (θ - 1) * x) ^ θ * (y ^ θ) ^ (1 - θ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_right_comm, ← ENNReal.rpow_add _ _ hy0 hyt]
    have h : (θ - 1) * θ + θ * (1 - θ) = 0 := by ring
    rw [h, ENNReal.rpow_zero, one_mul]
  have h := ENNReal.geom_mean_le_arith_mean2_weighted ⟨θ, h0.le⟩ ⟨1 - θ, by linarith⟩
    (y ^ (θ - 1) * x) (y ^ θ) (NNReal.eq (by show θ + (1 - θ) = 1; ring))
  rw [e, ENNReal.ofReal_eq_coe_nnreal h0.le,
    ENNReal.ofReal_eq_coe_nnreal (by linarith : (0 : ℝ) ≤ 1 - θ)]
  exact h

lemma rpow_sub_one_mul_le (y : ℝ≥0∞) {θ : ℝ} (h1 : θ < 1) :
    y ^ (θ - 1) * y ≤ y ^ θ := by
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]
    exact zero_le
  by_cases hyt : y = ⊤
  · rw [hyt, ENNReal.top_rpow_of_neg (by linarith), zero_mul]
    exact zero_le
  have e : y ^ (θ - 1) * y = y ^ (θ - 1) * y ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
  rw [e, ← ENNReal.rpow_add _ _ hy0 hyt]
  exact le_of_eq (by congr 1; ring)

/-- **Jensen from a weighted mean inequality.**  If `E[W Y^{θ-1} X] ≤ E[W Y^{θ-1} Y]`, then
`E[W X^θ] ≤ E[W Y^θ]`, for `0 < θ < 1`. -/
lemma lintegral_mul_rpow_le_of_weighted_le {μ : Measure Ω} {W X' Y : Ω → ℝ≥0∞}
    (hW : Measurable W) (hX : Measurable X') (hY : Measurable Y) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1)
    (h : ∫⁻ ω, W ω * Y ω ^ (θ - 1) * X' ω ∂μ ≤ ∫⁻ ω, W ω * Y ω ^ (θ - 1) * Y ω ∂μ) :
    ∫⁻ ω, W ω * X' ω ^ θ ∂μ ≤ ∫⁻ ω, W ω * Y ω ^ θ ∂μ := by
  have hpt : ∀ ω, W ω * X' ω ^ θ ≤ ENNReal.ofReal θ * (W ω * Y ω ^ (θ - 1) * X' ω)
      + ENNReal.ofReal (1 - θ) * (W ω * Y ω ^ θ) := fun ω => by
    refine (mul_le_mul' le_rfl (rpow_le_tangent (X' ω) (Y ω) h0 h1)).trans (le_of_eq ?_)
    ring
  have hm1 : Measurable fun ω => W ω * Y ω ^ (θ - 1) * X' ω :=
    (hW.mul (hY.pow_const _)).mul hX
  have hm2 : Measurable fun ω => W ω * Y ω ^ θ := hW.mul (hY.pow_const _)
  have hle : ∫⁻ ω, W ω * Y ω ^ (θ - 1) * Y ω ∂μ ≤ ∫⁻ ω, W ω * Y ω ^ θ ∂μ :=
    lintegral_mono fun ω => by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (rpow_sub_one_mul_le _ h1)
  have hsum : ENNReal.ofReal θ + ENNReal.ofReal (1 - θ) = 1 := by
    rw [← ENNReal.ofReal_add h0.le (by linarith), show θ + (1 - θ) = 1 by ring,
      ENNReal.ofReal_one]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
    lintegral_const_mul _ hm2]
  refine (add_le_add (mul_le_mul' le_rfl (h.trans hle)) le_rfl).trans (le_of_eq ?_)
  rw [← add_mul, hsum, one_mul]

variable {N : Kernel Ω (Atom X)} {P : Measure Ω}
variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)
variable {lam : Measure X} {ν : Measure ℝ}

/-! ### Measurability -/

section Measurability

variable [IsSFiniteKernel N]

lemma measurable_sol_restrict_add (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ) {A B : Set (Atom X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun u : (ℝ × X) × Ω =>
      sol ρ w t₀ g c ((N u.2).restrict A + (N u.2).restrict B) u.1 := by
  have hK : ∀ ω, (N.restrict hA + N.restrict hB) ω = (N ω).restrict A + (N ω).restrict B :=
    fun ω => by rw [add_apply, Kernel.restrict_apply, Kernel.restrict_apply]
  have h := measurable_sol_kernel ρ w t₀ g hρ hw hg c (N.restrict hA + N.restrict hB)
  simp only [hK] at h
  exact h

/-- Joint measurability in the point, the added atom and `ω`. -/
lemma measurable_sol_restrict_add_dirac
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (c : ℝ) {A B : Set (Atom X)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Measurable fun u : (ℝ × X) × (Atom X × Ω) =>
      sol ρ w t₀ g c ((N u.2.2).restrict A + ((N u.2.2).restrict B + Measure.dirac u.2.1))
        u.1 := by
  have hK : ∀ v : Atom X × Ω,
      ((N.restrict hA).comap Prod.snd measurable_snd
        + ((N.restrict hB).comap Prod.snd measurable_snd
          + Kernel.deterministic Prod.fst measurable_fst) : Kernel (Atom X × Ω) (Atom X)) v
      = (N v.2).restrict A + ((N v.2).restrict B + Measure.dirac v.1) := fun v => by
    rw [add_apply, add_apply, Kernel.comap_apply, Kernel.comap_apply,
      Kernel.deterministic_apply, Kernel.restrict_apply, Kernel.restrict_apply]
  have h := measurable_sol_kernel ρ w t₀ g hρ hw hg c
    ((N.restrict hA).comap Prod.snd measurable_snd
      + ((N.restrict hB).comap Prod.snd measurable_snd
        + Kernel.deterministic Prod.fst measurable_fst) : Kernel (Atom X × Ω) (Atom X))
  simp only [hK] at h
  exact h

end Measurability

/-! ### The functional `RK` -/

/-- `RK K (a, q) = u_m(a) u_m(q)^θ + κ ∫_{t₀}^{a.1} ∫ Z_m((r,v); a) Z_m((r,v); q)^θ BK K (r,v)`.
For `a = q` this is `BK (K + 1) (q)`. -/
noncomputable def RK (lam : Measure X) (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X)) (K : ℕ)
    (a q : ℝ × X) : ℝ≥0∞ :=
  sol ρ w t₀ g cs m a * sol ρ w t₀ g cs m q ^ θ
    + κ * ∫⁻ r in Ioo t₀ a.1, ∫⁻ v, solK ρ w cs m (r, v) a
        * phiK ρ w t₀ g lam cs θ κ m K q (r, v) ∂lam

lemma RK_self (cs : ℝ) {θ : ℝ} (h0 : 0 < θ) (κ : ℝ≥0∞) (m : Measure (Atom X)) (K : ℕ)
    (a : ℝ × X) :
    RK ρ w t₀ g lam cs θ κ m K a a = BK ρ w t₀ g lam cs θ κ m (K + 1) a :=
  BK_succ_eq ρ w t₀ g cs h0 κ m K a

lemma measurable_RK_kernel [SFinite lam]
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (cs θ : ℝ) (κ : ℝ≥0∞) (M : Kernel Ω (Atom X)) [IsSFiniteKernel M]
    (K : ℕ) (q : ℝ × X) :
    Measurable fun u : (ℝ × X) × Ω => RK ρ w t₀ g lam cs θ κ (M u.2) K u.1 q := by
  have hsol := measurable_sol_kernel ρ w t₀ g hρ hw hg cs M
  have hZ := measurable_solK_kernel ρ w hρ hw cs M
  have hB := measurable_BK_kernel ρ w t₀ g (lam := lam) hρ hw hg cs θ κ M K
  have hF : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) =>
      solK ρ w cs (M z.2.2) z.1 z.2.1 * phiK ρ w t₀ g lam cs θ κ (M z.2.2) K q z.1 := by
    have h1 := hZ.comp
      (by fun_prop : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) => ((z.1, z.2.1), z.2.2))
    have h2 := hZ.comp
      (by fun_prop : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) => ((z.1, q), z.2.2))
    have h3 := hB.comp
      (by fun_prop : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) => (z.1, z.2.2))
    unfold phiK
    exact h1.mul ((h2.pow_const θ).mul h3)
  have h4 := measurable_lintegral_Ioo_lintegral (lam := lam) t₀
    (T := fun u : (ℝ × X) × Ω => u.1.1) (measurable_fst.comp measurable_fst) hF
  have h5 : Measurable fun u : (ℝ × X) × Ω =>
      sol ρ w t₀ g cs (M u.2) u.1 * sol ρ w t₀ g cs (M u.2) q ^ θ := by
    have h6 := hsol.comp (by fun_prop : Measurable fun u : (ℝ × X) × Ω => (q, u.2))
    exact hsol.mul (h6.pow_const θ)
  unfold RK
  exact h5.add (h4.const_mul κ)

/-! ### The deterministic step -/

section Det

variable [SFinite lam] [SFinite ν]

/-- The inequality satisfied by `RK`, for a fixed configuration `m`: with `κ = ∫ w^{1+θ} dν` and
`∫ w dν = cl`,
`e^{-cl (q'.1 - t₀)} u_m(q') u_m(q)^θ
  + ∫ linkL_m(q', p) (RK K (p, q) + w(z)^θ Z_m(p; q)^θ RK K (p, p)) ds dy ν(dz) ≤ RK (K+1) (q', q)`. -/
lemma RK_step (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g)
    (cs : ℝ) {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ}
    (h0 : 0 < θ) (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q' q : ℝ × X) (hq' : t₀ ≤ q'.1) :
    ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀))))
        * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)
      + ∫⁻ p, linkL ρ w t₀ cs cl m q' p
          * (RK ρ w t₀ g lam cs θ (∫⁻ z, w z ^ (1 + θ) ∂ν) m K (p.1, p.2.1) q
            + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
              * RK ρ w t₀ g lam cs θ (∫⁻ z, w z ^ (1 + θ) ∂ν) m K (p.1, p.2.1) (p.1, p.2.1))
          ∂((volume : Measure ℝ).prod (lam.prod ν))
      ≤ RK ρ w t₀ g lam cs θ (∫⁻ z, w z ^ (1 + θ) ∂ν) m (K + 1) q' q := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0∞, κ = ∫⁻ z, w z ^ (1 + θ) ∂ν := ⟨_, rfl⟩
  rw [← hκ]
  have hu := measurable_sol ρ w t₀ g hρ.measurable hw hg.measurable cs m
  have hZ := measurable_solK ρ w hρ.measurable hw cs m
  have hB : ∀ J, Measurable (BK ρ w t₀ g lam cs θ κ m J) := fun J =>
    measurable_BK ρ w t₀ g hρ.measurable hw hg.measurable cs θ κ m J
  have hφ : ∀ J (a : ℝ × X), Measurable (phiK ρ w t₀ g lam cs θ κ m J a) := fun J a => by
    have h1 := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, a))
    exact (h1.pow_const θ).mul (hB J)
  have hZq' : Measurable fun z : ℝ × X => solK ρ w cs m z q' := by
    have h := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, q'))
    exact h
  have hZq : Measurable fun z : ℝ × X => solK ρ w cs m z q := by
    have h := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, q))
    exact h
  have hJm : Measurable fun a : ℝ × X => ∫⁻ r in Ioo t₀ a.1, ∫⁻ v,
      solK ρ w cs m (r, v) a * phiK ρ w t₀ g lam cs θ κ m K q (r, v) ∂lam := by
    have hF : Measurable fun z : (ℝ × X) × (ℝ × X) =>
        solK ρ w cs m z.1 z.2 * phiK ρ w t₀ g lam cs θ κ m K q z.1 :=
      hZ.mul ((hφ K q).comp measurable_fst)
    have h := measurable_lintegral_Ioo_lintegral (lam := lam) t₀ (T := fun a : ℝ × X => a.1)
      (F := fun z : (ℝ × X) × (ℝ × X) =>
        solK ρ w cs m z.1 z.2 * phiK ρ w t₀ g lam cs θ κ m K q z.1) measurable_fst hF
    exact h
  have hEz : Measurable fun z : ℝ × X =>
      ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) := by fun_prop
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ × X → ℝ≥0∞, G1 = fun z =>
      ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) * (solK ρ w cs m z q'
        * (sol ρ w t₀ g cs m z * sol ρ w t₀ g cs m q ^ θ)) := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ × X → ℝ≥0∞, G2 = fun z =>
      ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) * (solK ρ w cs m z q'
        * (κ * ∫⁻ r in Ioo t₀ z.1, ∫⁻ v, solK ρ w cs m (r, v) z
            * phiK ρ w t₀ g lam cs θ κ m K q (r, v) ∂lam)) := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3 : ℝ × X → ℝ≥0∞, G3 = fun z =>
      ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) * (solK ρ w cs m z q'
        * (solK ρ w cs m z q ^ θ * BK ρ w t₀ g lam cs θ κ m (K + 1) z)) := ⟨_, rfl⟩
  have hG1m : Measurable G1 := by
    rw [hG1]
    exact hEz.mul (hZq'.mul (hu.mul_const _))
  have hG2m : Measurable G2 := by
    rw [hG2]
    exact hEz.mul (hZq'.mul (hJm.const_mul _))
  have hG3m : Measurable G3 := by
    rw [hG3]
    exact hEz.mul (hZq'.mul ((hZq.pow_const θ).mul (hB (K + 1))))
  have hint : ∀ p : Atom X, linkL ρ w t₀ cs cl m q' p
        * (RK ρ w t₀ g lam cs θ κ m K (p.1, p.2.1) q
          + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
            * RK ρ w t₀ g lam cs θ κ m K (p.1, p.2.1) (p.1, p.2.1))
      = (if t₀ < p.1 ∧ p.1 < q'.1 then w p.2.2 * G1 (p.1, p.2.1) else 0)
        + (if t₀ < p.1 ∧ p.1 < q'.1 then w p.2.2 * G2 (p.1, p.2.1) else 0)
        + (if t₀ < p.1 ∧ p.1 < q'.1 then w p.2.2 ^ (1 + θ) * G3 (p.1, p.2.1) else 0) := by
    intro p
    by_cases hp : t₀ < p.1 ∧ p.1 < q'.1
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
        show linkL ρ w t₀ cs cl m q' p = w p.2.2
          * (ENNReal.ofReal (Real.exp (-(cl * (q'.1 - p.1)))) * solK ρ w cs m (p.1, p.2.1) q')
          from ite_eq_left hp, RK_self ρ w t₀ g cs h0 κ m K (p.1, p.2.1)]
      simp only [hG1, hG2, hG3, RK]
      rw [← mul_rpow_self (w p.2.2) h0.le]
      ring
    · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp,
        show linkL ρ w t₀ cs cl m q' p = 0 from ite_eq_right hp]
      simp
  have hw' : Measurable fun z : ℝ => w z ^ (1 + θ) := hw.pow_const _
  have hsum : ∫⁻ p, linkL ρ w t₀ cs cl m q' p
        * (RK ρ w t₀ g lam cs θ κ m K (p.1, p.2.1) q
          + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
            * RK ρ w t₀ g lam cs θ κ m K (p.1, p.2.1) (p.1, p.2.1))
        ∂((volume : Measure ℝ).prod (lam.prod ν))
      = ENNReal.ofReal cl * (∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G1 (s, y) ∂lam)
        + ENNReal.ofReal cl * (∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G2 (s, y) ∂lam)
        + κ * (∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G3 (s, y) ∂lam) := by
    rw [lintegral_congr hint,
      lintegral_add_right _ (measurable_intensity_integrand t₀ hw' hG3m q'.1),
      lintegral_add_right _ (measurable_intensity_integrand t₀ hw hG2m q'.1),
      lintegral_intensity w t₀ hw hG1m q'.1, lintegral_intensity w t₀ hw hG2m q'.1,
      lintegral_intensity (fun z => w z ^ (1 + θ)) t₀ hw' hG3m q'.1, hC, ← hκ]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ≥0∞, Φ = fun r => ∫⁻ v, solK ρ w cs m (r, v) q'
      * phiK ρ w t₀ g lam cs θ κ m (K + 1) q (r, v) ∂lam := ⟨_, rfl⟩
  have hΦm : Measurable Φ := by
    rw [hΦ]
    have h0' : Measurable fun z : ℝ × X =>
        solK ρ w cs m z q' * phiK ρ w t₀ g lam cs θ κ m (K + 1) q z := hZq'.mul (hφ (K + 1) q)
    exact h0'.lintegral_prod_right'
  have hE : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) := by
    fun_prop
  have hT1 : ∀ s ∈ Ioo t₀ q'.1, ∫⁻ y, G1 (s, y) ∂lam
      ≤ ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
        * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ) := by
    intro s hs
    have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q' * sol ρ w t₀ g cs m (s, y) := by
      have h1 := hZq'.comp (by fun_prop : Measurable fun y : X => (s, y))
      have h2 := hu.comp (by fun_prop : Measurable fun y : X => (s, y))
      exact h1.mul h2
    have e : ∀ y, G1 (s, y) = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
        * sol ρ w t₀ g cs m q ^ θ * (solK ρ w cs m (s, y) q' * sol ρ w t₀ g cs m (s, y)) :=
      fun y => by
        simp only [hG1]
        ring
    simp_rw [e]
    rw [lintegral_const_mul _ hmy]
    refine (mul_le_mul' le_rfl
      (lintegral_solK_mul_sol_le ρ w t₀ g hρ hw hg cs m hs.1 q' hs.2)).trans (le_of_eq ?_)
    ring
  have hT2 : ∀ s ∈ Ioo t₀ q'.1, ∫⁻ y, G2 (s, y) ∂lam
      ≤ ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * (κ * ∫⁻ r in Ioo t₀ s, Φ r) := by
    intro s hs
    have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q'
        * ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y)
            * phiK ρ w t₀ g lam cs θ κ m K q (r, v) ∂lam := by
      have h1 := hZq'.comp (by fun_prop : Measurable fun y : X => (s, y))
      have h2 := hJm.comp (by fun_prop : Measurable fun y : X => (s, y))
      exact h1.mul h2
    have e : ∀ y, G2 (s, y) = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * κ
        * (solK ρ w cs m (s, y) q' * ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y)
            * phiK ρ w t₀ g lam cs θ κ m K q (r, v) ∂lam) := fun y => by
      simp only [hG2]
      ring
    simp_rw [e]
    rw [lintegral_const_mul _ hmy]
    have hle : ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) q'
          * phiK ρ w t₀ g lam cs θ κ m K q (r, v) ∂lam ≤ ∫⁻ r in Ioo t₀ s, Φ r := by
      rw [hΦ]
      exact lintegral_mono fun r => lintegral_mono fun v => mul_le_mul' le_rfl
        (mul_le_mul' le_rfl (BK_le_succ ρ w t₀ g cs θ κ m K (r, v)))
    refine (mul_le_mul' le_rfl ((lintegral_solK_mul_lintegral_le ρ w t₀ hρ hw cs m (hφ K q) q'
      hs.2).trans hle)).trans (le_of_eq ?_)
    ring
  have hT3 : ∀ s : ℝ, ∫⁻ y, G3 (s, y) ∂lam
      = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s := by
    intro s
    have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q'
        * phiK ρ w t₀ g lam cs θ κ m (K + 1) q (s, y) := by
      have h := (hZq'.mul (hφ (K + 1) q)).comp (by fun_prop : Measurable fun y : X => (s, y))
      exact h
    have e : ∀ y, G3 (s, y) = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
        * (solK ρ w cs m (s, y) q' * phiK ρ w t₀ g lam cs θ κ m (K + 1) q (s, y)) := fun y => by
      simp only [hG3, phiK]
    simp_rw [e]
    rw [lintegral_const_mul _ hmy, hΦ]
  have hx : Real.exp (-(cl * (q'.1 - t₀))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hcl (sub_nonneg.mpr hq')))
  have hone : ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀))))
      + ENNReal.ofReal (1 - Real.exp (-(cl * (q'.1 - t₀)))) = 1 := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hx)]
    simp
  have hEJ : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
      * ∫⁻ r in Ioo t₀ s, Φ r := hE.mul (measurable_lintegral_Ioo t₀ hΦm)
  have h1D := lintegral_Ioo_exp_mul_lintegral_Ioo t₀ hcl hΦm q'.1
  have hI1 : ∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G1 (s, y) ∂lam
      ≤ (∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))))
        * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ) := by
    rw [← lintegral_mul_const _ hE]
    exact setLIntegral_mono' measurableSet_Ioo hT1
  have hI2 : ∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G2 (s, y) ∂lam
      ≤ κ * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
        * ∫⁻ r in Ioo t₀ s, Φ r := by
    rw [← lintegral_const_mul _ hEJ]
    refine (setLIntegral_mono' measurableSet_Ioo hT2).trans (le_of_eq ?_)
    refine lintegral_congr fun s => ?_
    ring
  have hI3 : ∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G3 (s, y) ∂lam
      = ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s :=
    lintegral_congr fun s => hT3 s
  have hgoal : RK ρ w t₀ g lam cs θ κ m (K + 1) q' q
      = sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ + κ * ∫⁻ r in Ioo t₀ q'.1, Φ r := by
    rw [hΦ, RK]
  rw [hsum, hI3, hgoal]
  refine (add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hI1)
    (mul_le_mul' le_rfl hI2)) le_rfl)).trans (le_of_eq ?_)
  calc ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀))))
          * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)
        + (ENNReal.ofReal cl * ((∫⁻ s in Ioo t₀ q'.1,
              ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))))
            * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ))
          + ENNReal.ofReal cl * (κ * ∫⁻ s in Ioo t₀ q'.1,
              ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * ∫⁻ r in Ioo t₀ s, Φ r)
          + κ * (∫⁻ s in Ioo t₀ q'.1,
              ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s))
      = (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)
          * (ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀))))
            + ENNReal.ofReal cl * ∫⁻ s in Ioo t₀ q'.1,
                ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))))
        + κ * (ENNReal.ofReal cl * (∫⁻ s in Ioo t₀ q'.1,
              ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * ∫⁻ r in Ioo t₀ s, Φ r)
            + ∫⁻ s in Ioo t₀ q'.1,
              ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s) := by ring
    _ = sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ + κ * ∫⁻ r in Ioo t₀ q'.1, Φ r := by
        rw [lintegral_Ioo_exp_sub hcl hq', hone, h1D, mul_one]

end Det

/-! ### The moment bound, with a random first configuration -/

section Random

variable [SFinite lam] [SFinite ν] [MeasurableSingletonClass X] [IsSFiniteKernel N]

omit [MeasurableSingletonClass X] [IsSFiniteKernel N] in
/-- Integration against `ds lam(dy) ν(dz)` of a function that vanishes unless the mark is in
`T`. -/
lemma lintegral_markInd_mul {T : Set ℝ} (hT : MeasurableSet T) (f : Atom X → ℝ≥0∞) :
    ∫⁻ p, markInd T p * f p ∂((volume : Measure ℝ).prod (lam.prod ν))
      = ∫⁻ p, f p ∂((volume : Measure ℝ).prod (lam.prod (ν.restrict T))) := by
  rw [← lintegral_restrict_markSet hT]
  congr 1
  have e : markSet (X := X) T = (univ : Set ℝ) ×ˢ ((univ : Set X) ×ˢ T) := by
    ext p
    simp [markSet]
  rw [e, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_univ]

/-- The mean inequality of `MarkSplit.lean`, with a density `D(N)` that does not change when
an atom with mark in `T` and time after `t₀` is added. -/
lemma lintegral_mul_sol_restrict_add_le [SFinite P] {A : Set (Atom X)} (hA : MeasurableSet A)
    {T : Set ℝ} (hT : MeasurableSet T) (hAT : ∀ p ∈ A, p.2.2 ∉ T)
    (hM : MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z in T, w z ∂ν = ENNReal.ofReal cl)
    (D : Measure (Atom X) → ℝ≥0∞) (hD : Measurable fun ω => D (N ω))
    (hinv : ∀ ω p, p ∈ afterSet (X := X) T t₀ → D (N ω + Measure.dirac p) = D (N ω))
    (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, D (N ω) * sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ∂P
      ≤ ∫⁻ ω, D (N ω) * sol ρ w t₀ g cs ((N ω).restrict A) q ∂P := by
  have hS : MeasurableSet (markSet (X := X) T) := measurableSet_markSet hT
  have hU : Measurable fun ω : Ω =>
      sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q := by
    have h := (measurable_sol_restrict_add (N := N) ρ w t₀ g hρ.measurable hw hg.measurable
      (cs + cl) hA hS).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hV : Measurable fun ω : Ω => sol ρ w t₀ g cs ((N ω).restrict A) q := by
    have h := (measurable_sol_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs
      hA).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have h := lintegral_sol_restrict_add_le ρ w t₀ g hA hT hAT (hM.withDensity D hD hinv) hρ hw hg
    cs hcl hC q hq
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hU,
    lintegral_withDensity_eq_lintegral_mul _ hD hV] at h
  exact h

/-- **Induction over the number of atoms with marks in `T`**, with the random first
configuration `N|_A`. -/
theorem lintegral_solL_mul_sol_restrict_rpow_le {A : Set (Atom X)} (hA : MeasurableSet A)
    {T : Set ℝ} (hT : MeasurableSet T) (hAT : ∀ p ∈ A, p.2.2 ∉ T)
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z in T, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (K : ℕ) :
    ∀ (P : Measure Ω) [SFinite P],
      MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)) →
      ∀ q' q : ℝ × X, t₀ ≤ q'.1 → q'.1 ≤ q.1 →
      ∫⁻ ω, solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q'
          * sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ^ θ ∂P
        ≤ ∫⁻ ω, RK ρ w t₀ g lam cs θ (∫⁻ z in T, w z ^ (1 + θ) ∂ν) ((N ω).restrict A) K q' q
            ∂P := by
  have hS : MeasurableSet (markSet (X := X) T) := measurableSet_markSet hT
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0∞, κ = ∫⁻ z in T, w z ^ (1 + θ) ∂ν := ⟨_, rfl⟩
  rw [← hκ]
  -- the functions of the configuration that appear in the proof
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ × X → Measure (Atom X) → ℝ≥0∞, L = fun J a n =>
      solL ρ w t₀ g cs cl (n.restrict A) (n.restrict (markSet T)) J a := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ × X → Measure (Atom X) → ℝ≥0∞, U = fun a n =>
      sol ρ w t₀ g (cs + cl) (n.restrict A + n.restrict (markSet T)) a := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : ℝ × X → Measure (Atom X) → ℝ≥0∞, S = fun a n =>
      sol ρ w t₀ g cs (n.restrict A) a := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ × X → ℝ × X → Measure (Atom X) → ℝ≥0∞, Z = fun a b n =>
      solK ρ w cs (n.restrict A) a b := ⟨_, rfl⟩
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℝ × X → Atom X → Measure (Atom X) → ℝ≥0∞, Lk = fun b p n =>
      linkL ρ w t₀ cs cl (n.restrict A) b p := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ × X → ℝ × X → Measure (Atom X) → ℝ≥0∞, R = fun J a b n =>
      RK ρ w t₀ g lam cs θ κ (n.restrict A) J a b := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℕ → ℝ × X → Measure (Atom X) → ℝ≥0∞, Bf = fun J a n =>
      BK ρ w t₀ g lam cs θ κ (n.restrict A) J a := ⟨_, rfl⟩
  suffices H : ∀ K, ∀ (P : Measure Ω) [SFinite P],
      MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)) →
      ∀ q' q : ℝ × X, t₀ ≤ q'.1 → q'.1 ≤ q.1 →
      ∫⁻ ω, L K q' (N ω) * U q (N ω) ^ θ ∂P ≤ ∫⁻ ω, R K q' q (N ω) ∂P by
    intro P _ hM q' q hq' hq
    have h := H K P hM q' q hq' hq
    rw [hL, hU, hR] at h
    exact h
  -- measurability
  have hLm : ∀ J, Measurable fun u : (ℝ × X) × Ω => L J u.1 (N u.2) := fun J => by
    rw [hL]
    exact measurable_solL_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs cl hA hS J
  have hUm : Measurable fun u : (ℝ × X) × Ω => U u.1 (N u.2) := by
    rw [hU]
    exact measurable_sol_restrict_add (N := N) ρ w t₀ g hρ.measurable hw hg.measurable
      (cs + cl) hA hS
  have hSm : Measurable fun u : (ℝ × X) × Ω => S u.1 (N u.2) := by
    rw [hSd]
    exact measurable_sol_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs hA
  have hZm : Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω => Z u.1.1 u.1.2 (N u.2) := by
    have h := measurable_solK_kernel ρ w hρ.measurable hw cs (N.restrict hA)
    simp only [Kernel.restrict_apply] at h
    rw [hZ]
    exact h
  have hLkm : Measurable fun u : ((ℝ × X) × Atom X) × Ω => Lk u.1.1 u.1.2 (N u.2) := by
    rw [hLk]
    exact measurable_linkL_restrict (N := N) ρ w t₀ hρ.measurable hw cs cl hA
  have hRm : ∀ J (b : ℝ × X), Measurable fun u : (ℝ × X) × Ω => R J u.1 b (N u.2) :=
    fun J b => by
      have h := measurable_RK_kernel ρ w t₀ g (lam := lam) hρ.measurable hw hg.measurable cs θ κ
        (N.restrict hA) J b
      simp only [Kernel.restrict_apply] at h
      rw [hR]
      exact h
  have hBm : ∀ J, Measurable fun u : (ℝ × X) × Ω => Bf J u.1 (N u.2) := fun J => by
    have h := measurable_BK_kernel ρ w t₀ g (lam := lam) hρ.measurable hw hg.measurable cs θ κ
      (N.restrict hA) J
    simp only [Kernel.restrict_apply] at h
    rw [hBf]
    exact h
  -- adding an atom with mark in `T`
  have hinvA : ∀ (n : Measure (Atom X)) (p : Atom X), p ∈ markSet (X := X) T →
      (n + Measure.dirac p).restrict A = n.restrict A := fun n p hp =>
    restrict_add_dirac_of_notMem hA n (fun h => hAT p h hp)
  have hinvT : ∀ (n : Measure (Atom X)) (p : Atom X), p ∈ markSet (X := X) T →
      (n + Measure.dirac p).restrict (markSet T) = n.restrict (markSet T) + Measure.dirac p :=
    fun n p hp => restrict_add_dirac_of_mem hS n hp
  have hSinv : ∀ a n p, p ∈ markSet (X := X) T → S a (n + Measure.dirac p) = S a n := by
    intro a n p hp
    rw [hSd]
    beta_reduce
    rw [hinvA n p hp]
  have hZinv : ∀ a b n p, p ∈ markSet (X := X) T → Z a b (n + Measure.dirac p) = Z a b n := by
    intro a b n p hp
    rw [hZ]
    beta_reduce
    rw [hinvA n p hp]
  have hLkinv : ∀ b p' n p, p ∈ markSet (X := X) T →
      Lk b p' (n + Measure.dirac p) = Lk b p' n := by
    intro b p' n p hp
    rw [hLk]
    beta_reduce
    rw [hinvA n p hp]
  have hRinv : ∀ J a b n p, p ∈ markSet (X := X) T →
      R J a b (n + Measure.dirac p) = R J a b n := by
    intro J a b n p hp
    rw [hR]
    beta_reduce
    rw [hinvA n p hp]
  have hBinv : ∀ J a n p, p ∈ markSet (X := X) T → Bf J a (n + Measure.dirac p) = Bf J a n := by
    intro J a n p hp
    rw [hBf]
    beta_reduce
    rw [hinvA n p hp]
  have hLinv : ∀ J a n p, p ∈ markSet (X := X) T → a.1 ≤ p.1 →
      L J a (n + Measure.dirac p) = L J a n := by
    intro J a n p hp hle
    rw [hL]
    beta_reduce
    rw [hinvA n p hp, hinvT n p hp, solL_add_dirac ρ w t₀ g cs cl _ _ p J a hle]
  have hUδ : ∀ a n p, p ∈ markSet (X := X) T → U a (n + Measure.dirac p)
      = sol ρ w t₀ g (cs + cl) (n.restrict A + (n.restrict (markSet T) + Measure.dirac p)) a := by
    intro a n p hp
    rw [hU]
    beta_reduce
    rw [hinvA n p hp, hinvT n p hp]
  have hUinv : ∀ a n p, p ∈ markSet (X := X) T → a.1 ≤ p.1 →
      U a (n + Measure.dirac p) = U a n := by
    intro a n p hp hle
    rw [hUδ a n p hp, ← add_assoc, sol_add_dirac ρ w t₀ g (cs + cl) _ p a hle, hU]
  have hRself : ∀ J a n, R J a a n = Bf (J + 1) a n := by
    intro J a n
    rw [hR, hBf]
    exact RK_self ρ w t₀ g cs h0 κ (n.restrict A) J a
  have hL0 : ∀ a n, L 0 a n = 0 := by
    intro a n
    rw [hL]
    rfl
  have hLsucc : ∀ J a n, L (J + 1) a n
      = ENNReal.ofReal (Real.exp (-(cl * (a.1 - t₀)))) * S a n
        + ∫⁻ p, markInd T p * (Lk a p n * L J (p.1, p.2.1) n) ∂n := by
    intro J a n
    rw [hL, hSd, hLk]
    beta_reduce
    rw [← lintegral_restrict_markSet hT]
    rfl
  -- the mean inequality with a density, at the level `t₀`
  have hmean : ∀ (P : Measure Ω) [SFinite P],
      MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)) →
      ∀ (D : Measure (Atom X) → ℝ≥0∞), (Measurable fun ω => D (N ω)) →
      (∀ ω p, p ∈ afterSet (X := X) T t₀ → D (N ω + Measure.dirac p) = D (N ω)) →
      ∀ q : ℝ × X, t₀ ≤ q.1 → ∫⁻ ω, D (N ω) * U q (N ω) ∂P ≤ ∫⁻ ω, D (N ω) * S q (N ω) ∂P := by
    intro P _ hM D hD hinv q hq
    have h := lintegral_mul_sol_restrict_add_le ρ w t₀ g hA hT hAT hM hρ hw hg cs hcl hC D hD
      hinv q hq
    rw [hU, hSd]
    exact h
  intro K
  induction K with
  | zero =>
    intro P _ _ q' q _ _
    simp [hL0]
  | succ K ih =>
    intro P _ hM q' q hq' hq
    have hUq : ∀ a : ℝ × X, Measurable fun ω : Ω => U a (N ω) := fun a => by
      have h := hUm.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (a, ω))
      exact h
    have hSq : ∀ a : ℝ × X, Measurable fun ω : Ω => S a (N ω) := fun a => by
      have h := hSm.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (a, ω))
      exact h
    have hLq : ∀ a : ℝ × X, Measurable fun ω : Ω => L K a (N ω) := fun a => by
      have h := (hLm K).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (a, ω))
      exact h
    have hZq : ∀ a b : ℝ × X, Measurable fun ω : Ω => Z a b (N ω) := fun a b => by
      have h := hZm.comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((a, b), ω))
      exact h
    have hLkq : ∀ (b : ℝ × X) (p : Atom X), Measurable fun ω : Ω => Lk b p (N ω) := fun b p => by
      have h := hLkm.comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((b, p), ω))
      exact h
    have hRq : ∀ a b : ℝ × X, Measurable fun ω : Ω => R K a b (N ω) := fun a b => by
      have h := (hRm K b).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (a, ω))
      exact h
    have hBq : ∀ a : ℝ × X, Measurable fun ω : Ω => Bf (K + 1) a (N ω) := fun a => by
      have h := (hBm (K + 1)).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (a, ω))
      exact h
    -- joint measurability in the atom and `ω`
    have hlq : Measurable fun u : Atom X × Ω => Lk q' u.1 (N u.2) := by
      have h := hLkm.comp (by fun_prop : Measurable fun u : Atom X × Ω => ((q', u.1), u.2))
      exact h
    have hLp : Measurable fun u : Atom X × Ω => L K (u.1.1, u.1.2.1) (N u.2) := by
      have h := (hLm K).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
      exact h
    have hInd : Measurable fun u : Atom X × Ω => markInd T u.1 :=
      (measurable_markInd hT).comp measurable_fst
    obtain ⟨E, hE⟩ : ∃ E : ℝ≥0∞, E = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀)))) :=
      ⟨_, rfl⟩
    -- the test function of the Mecke equation
    obtain ⟨F, hF⟩ : ∃ F : Atom X → Measure (Atom X) → ℝ≥0∞, F = fun p n =>
        markInd T p * (Lk q' p n * L K (p.1, p.2.1) n * U q n ^ θ) := ⟨_, rfl⟩
    have hF0 : ∀ p m, p ∉ afterSet (X := X) T t₀ → F p m = 0 := by
      intro p m hp
      rw [hF]
      beta_reduce
      by_cases hpT : p ∈ markSet (X := X) T
      · have hlink : Lk q' p m = 0 := by
          rw [hLk]
          exact ite_eq_right fun hc => hp ⟨hpT, hc.1⟩
        rw [hlink, zero_mul, zero_mul, mul_zero]
      · rw [markInd_of_notMem hpT, zero_mul]
    have hF1 : Measurable fun u : Atom X × Ω => F u.1 (N u.2) := by
      rw [hF]
      exact hInd.mul ((hlq.mul hLp).mul (((hUq q).comp measurable_snd).pow_const θ))
    have hUd : Measurable fun u : Atom X × Ω => sol ρ w t₀ g (cs + cl)
        ((N u.2).restrict A + ((N u.2).restrict (markSet T) + Measure.dirac u.1)) q := by
      have h := (measurable_sol_restrict_add_dirac (N := N) ρ w t₀ g hρ.measurable hw
        hg.measurable (cs + cl) hA hS).comp
        (measurable_const.prodMk measurable_id : Measurable fun u : Atom X × Ω => (q, u))
      exact h
    have hpt : ∀ (p : Atom X) (ω : Ω), F p (N ω + Measure.dirac p)
        = markInd T p * (Lk q' p (N ω) * L K (p.1, p.2.1) (N ω)
          * sol ρ w t₀ g (cs + cl)
              ((N ω).restrict A + ((N ω).restrict (markSet T) + Measure.dirac p)) q ^ θ) := by
      intro p ω
      rw [hF]
      beta_reduce
      by_cases hpT : p ∈ markSet (X := X) T
      · rw [hLkinv q' p (N ω) p hpT, hLinv K (p.1, p.2.1) (N ω) p hpT le_rfl,
          hUδ q (N ω) p hpT]
      · rw [markInd_of_notMem hpT, zero_mul, zero_mul]
    have hF2 : Measurable fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1) := by
      have e : (fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1))
          = fun u => markInd T u.1 * (Lk q' u.1 (N u.2) * L K (u.1.1, u.1.2.1) (N u.2)
            * sol ρ w t₀ g (cs + cl)
                ((N u.2).restrict A + ((N u.2).restrict (markSet T) + Measure.dirac u.1))
                q ^ θ) :=
        funext fun u => hpt u.1 u.2
      rw [e]
      exact hInd.mul ((hlq.mul hLp).mul (hUd.pow_const θ))
    have e1 : ∀ ω, L (K + 1) q' (N ω) * U q (N ω) ^ θ
        = E * S q' (N ω) * U q (N ω) ^ θ + ∫⁻ p, F p (N ω) ∂(N ω) := by
      intro ω
      have hmω : Measurable fun p : Atom X =>
          markInd T p * (Lk q' p (N ω) * L K (p.1, p.2.1) (N ω)) := by
        have h := (hInd.mul (hlq.mul hLp)).comp
          (measurable_id.prodMk measurable_const : Measurable fun p : Atom X => (p, ω))
        exact h
      rw [hLsucc K q' (N ω), add_mul, ← lintegral_mul_const _ hmω, hF, hE]
      congr 1
      refine lintegral_congr fun p => ?_
      ring
    have hΨ : Measurable fun ω : Ω => E * S q' (N ω) * U q (N ω) ^ θ :=
      ((hSq q').const_mul E).mul ((hUq q).pow_const θ)
    rw [lintegral_congr e1, lintegral_add_left hΨ, hM.mecke F hF0 hF1 hF2]
    -- the term without atom
    have hTA : ∫⁻ ω, E * S q' (N ω) * U q (N ω) ^ θ ∂P
        ≤ ∫⁻ ω, E * S q' (N ω) * S q (N ω) ^ θ ∂P := by
      refine lintegral_mul_rpow_le_of_weighted_le ((hSq q').const_mul E) (hUq q) (hSq q) h0 h1 ?_
      have hD : Measurable fun ω : Ω => E * S q' (N ω) * S q (N ω) ^ (θ - 1) :=
        ((hSq q').const_mul E).mul ((hSq q).pow_const _)
      exact hmean P hM (fun n => E * S q' n * S q n ^ (θ - 1)) hD
        (fun ω p hp => by
          rw [hSinv q' (N ω) p hp.1, hSinv q (N ω) p hp.1]) q (hq'.trans hq)
    -- the term at an atom `p`
    have hb : ∀ p : Atom X, ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P
        ≤ ∫⁻ ω, markInd T p * (Lk q' p (N ω) * (R K (p.1, p.2.1) q (N ω)
            + w p.2.2 ^ θ * Z (p.1, p.2.1) q (N ω) ^ θ * Bf (K + 1) (p.1, p.2.1) (N ω))) ∂P := by
      intro p
      by_cases hpT : p ∈ markSet (X := X) T
      swap
      · have hz : ∀ ω, F p (N ω + Measure.dirac p) = 0 := fun ω => by
          rw [hpt p ω, markInd_of_notMem hpT, zero_mul]
        simp [hz]
      by_cases hp : t₀ < p.1 ∧ p.1 < q'.1
      swap
      · have hlink : ∀ ω, Lk q' p (N ω) = 0 := fun ω => by
          rw [hLk]
          exact ite_eq_right hp
        have hz : ∀ ω, F p (N ω + Measure.dirac p) = 0 := fun ω => by
          rw [hpt p ω, hlink ω, zero_mul, zero_mul, mul_zero]
        simp [hz]
      have hpq : p.1 < q.1 := hp.2.trans_le hq
      obtain ⟨p', hp'⟩ : ∃ p' : ℝ × X, p' = (p.1, p.2.1) := ⟨_, rfl⟩
      have hp'1 : p'.1 = p.1 := by rw [hp']
      rw [← hp']
      have hpt' : ∀ ω, F p (N ω + Measure.dirac p)
          = Lk q' p (N ω) * L K p' (N ω) * sol ρ w t₀ g (cs + cl)
              ((N ω).restrict A + ((N ω).restrict (markSet T) + Measure.dirac p)) q ^ θ :=
        fun ω => by rw [hpt p ω, markInd_of_mem hpT, one_mul, hp']
      rw [lintegral_congr hpt', markInd_of_mem hpT]
      simp only [one_mul]
      -- the profile started at `p`
      have hK : IsHarmonic ρ lam p.1 (kprof ρ p.1 p.2.1) := isHarmonic_kprof ρ hρ p.1 p.2.1
      obtain ⟨V, hV⟩ : ∃ V : Measure (Atom X) → ℝ≥0∞, V = fun n =>
          sol ρ w p.1 (kprof ρ p.1 p.2.1) (cs + cl) (n.restrict A + n.restrict (markSet T)) q :=
        ⟨_, rfl⟩
      have hVm : Measurable fun ω : Ω => V (N ω) := by
        have h := (measurable_sol_restrict_add (N := N) ρ w p.1 (kprof ρ p.1 p.2.1)
          hρ.measurable hw hK.measurable (cs + cl) hA hS).comp
          (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
        rw [hV]
        exact h
      have hZV : ∀ n, Z p' q n = sol ρ w p.1 (kprof ρ p.1 p.2.1) cs (n.restrict A) q := by
        intro n
        rw [hZ, hp']
        rfl
      -- adding the atom `p`
      have hadd : ∀ ω, Lk q' p (N ω) * L K p' (N ω) * sol ρ w t₀ g (cs + cl)
            ((N ω).restrict A + ((N ω).restrict (markSet T) + Measure.dirac p)) q ^ θ
          ≤ Lk q' p (N ω) * (L K p' (N ω) * U q (N ω) ^ θ)
            + w p.2.2 ^ θ * (Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ) * V (N ω) ^ θ) := by
        intro ω
        have h := sol_add_dirac_le ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl)
          ((N ω).restrict A + (N ω).restrict (markSet T)) p hp.1 q hpq
        rw [add_assoc] at h
        have hU1 : U q (N ω)
            = sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q := by
          rw [hU]
        have hU2 : U p' (N ω) = sol ρ w t₀ g (cs + cl)
            ((N ω).restrict A + (N ω).restrict (markSet T)) (p.1, p.2.1) := by
          rw [hU, hp']
        have hV1 : V (N ω) = sol ρ w p.1 (kprof ρ p.1 p.2.1) (cs + cl)
            ((N ω).restrict A + (N ω).restrict (markSet T)) q := by
          rw [hV]
        rw [← hU1, ← hU2, ← hV1] at h
        refine (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow h h0.le).trans
          (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1.le))).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le]
        ring
      have hm1 : Measurable fun ω : Ω => Lk q' p (N ω) * (L K p' (N ω) * U q (N ω) ^ θ) :=
        (hLkq q' p).mul ((hLq p').mul ((hUq q).pow_const θ))
      have hW : Measurable fun ω : Ω => Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ) :=
        (hLkq q' p).mul ((hLq p').mul ((hUq p').pow_const θ))
      have hm2 : Measurable fun ω : Ω =>
          Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ) * V (N ω) ^ θ :=
        hW.mul (hVm.pow_const θ)
      refine (lintegral_mono hadd).trans ?_
      rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
      -- first part: the induction hypothesis under the density `Lk q' p`
      have hP1 : ∫⁻ ω, Lk q' p (N ω) * (L K p' (N ω) * U q (N ω) ^ θ) ∂P
          ≤ ∫⁻ ω, Lk q' p (N ω) * R K p' q (N ω) ∂P := by
        have hMw := hM.withDensity (Lk q' p) (hLkq q' p)
          (fun ω p'' hp'' => hLkinv q' p (N ω) p'' hp''.1)
        have hLU : Measurable fun ω : Ω => L K p' (N ω) * U q (N ω) ^ θ :=
          (hLq p').mul ((hUq q).pow_const θ)
        have h := ih _ hMw p' q (by rw [hp'1]; exact hp.1.le) (by rw [hp'1]; exact hpq.le)
        rw [lintegral_withDensity_eq_lintegral_mul _ (hLkq q' p) hLU,
          lintegral_withDensity_eq_lintegral_mul _ (hLkq q' p) (hRq p' q)] at h
        exact h
      -- second part: Jensen for the kernel started at `p`, then the induction hypothesis
      have hP2 : ∫⁻ ω, Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ) * V (N ω) ^ θ ∂P
          ≤ ∫⁻ ω, Lk q' p (N ω) * (Z p' q (N ω) ^ θ * Bf (K + 1) p' (N ω)) ∂P := by
        have hJ : ∫⁻ ω, Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ) * V (N ω) ^ θ ∂P
            ≤ ∫⁻ ω, Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ) * Z p' q (N ω) ^ θ ∂P := by
          refine lintegral_mul_rpow_le_of_weighted_le hW hVm (hZq p' q) h0 h1 ?_
          have hD : Measurable fun ω : Ω => Lk q' p (N ω) * (L K p' (N ω) * U p' (N ω) ^ θ)
              * Z p' q (N ω) ^ (θ - 1) := hW.mul ((hZq p' q).pow_const _)
          have hMp : MeckeOn (afterSet T p.1) N P ((volume : Measure ℝ).prod (lam.prod ν)) :=
            hM.mono fun p'' hp'' => ⟨hp''.1, hp.1.trans hp''.2⟩
          have h := lintegral_mul_sol_restrict_add_le ρ w p.1 (kprof ρ p.1 p.2.1) hA hT hAT hMp
            hρ hw hK cs hcl hC
            (fun n => Lk q' p n * (L K p' n * U p' n ^ θ) * Z p' q n ^ (θ - 1)) hD
            (fun ω p'' hp'' => by
              rw [hLkinv q' p (N ω) p'' hp''.1,
                hLinv K p' (N ω) p'' hp''.1 (by rw [hp'1]; exact hp''.2.le),
                hUinv p' (N ω) p'' hp''.1 (by rw [hp'1]; exact hp''.2.le),
                hZinv p' q (N ω) p'' hp''.1]) q hpq.le
          simp only [← hZV] at h
          rw [hV]
          exact h
        refine hJ.trans ?_
        have hDen : Measurable fun ω : Ω => Lk q' p (N ω) * Z p' q (N ω) ^ θ :=
          (hLkq q' p).mul ((hZq p' q).pow_const θ)
        have hLU : Measurable fun ω : Ω => L K p' (N ω) * U p' (N ω) ^ θ :=
          (hLq p').mul ((hUq p').pow_const θ)
        have hMw := hM.withDensity (fun n => Lk q' p n * Z p' q n ^ θ) hDen
          (fun ω p'' hp'' => by
            rw [hLkinv q' p (N ω) p'' hp''.1, hZinv p' q (N ω) p'' hp''.1])
        have h := ih _ hMw p' p' (by rw [hp'1]; exact hp.1.le) le_rfl
        beta_reduce at h
        rw [lintegral_withDensity_eq_lintegral_mul _ hDen hLU,
          lintegral_withDensity_eq_lintegral_mul _ hDen (hRq p' p')] at h
        refine (le_of_eq (lintegral_congr fun ω => ?_)).trans (h.trans
          (le_of_eq (lintegral_congr fun ω => ?_)))
        · simp only [Pi.mul_apply]
          ring
        · simp only [Pi.mul_apply]
          rw [hRself K p' (N ω)]
          ring
      have hm3 : Measurable fun ω : Ω => Lk q' p (N ω) * R K p' q (N ω) :=
        (hLkq q' p).mul (hRq p' q)
      have hm4 : Measurable fun ω : Ω =>
          Lk q' p (N ω) * (Z p' q (N ω) ^ θ * Bf (K + 1) p' (N ω)) :=
        (hLkq q' p).mul (((hZq p' q).pow_const θ).mul (hBq p'))
      refine (add_le_add hP1 (mul_le_mul' le_rfl hP2)).trans (le_of_eq ?_)
      rw [← lintegral_const_mul _ hm4, ← lintegral_add_left hm3]
      refine lintegral_congr fun ω => ?_
      ring
    refine (add_le_add hTA (lintegral_mono hb)).trans ?_
    -- exchange the integrals, then the deterministic step for each `ω`
    have hjoint : Measurable fun u : Atom X × Ω => markInd T u.1 * (Lk q' u.1 (N u.2)
        * (R K (u.1.1, u.1.2.1) q (N u.2) + w u.1.2.2 ^ θ * Z (u.1.1, u.1.2.1) q (N u.2) ^ θ
          * Bf (K + 1) (u.1.1, u.1.2.1) (N u.2))) := by
      have h1 := (hRm K q).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
      have h2 := hZm.comp
        (by fun_prop : Measurable fun u : Atom X × Ω => (((u.1.1, u.1.2.1), q), u.2))
      have h3 := (hBm (K + 1)).comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
      have h4 : Measurable fun u : Atom X × Ω => w u.1.2.2 ^ θ :=
        (hw.comp (by fun_prop : Measurable fun u : Atom X × Ω => u.1.2.2)).pow_const θ
      exact hInd.mul (hlq.mul (h1.add ((h4.mul (h2.pow_const θ)).mul h3)))
    have hsw : ∫⁻ p, ∫⁻ ω, markInd T p * (Lk q' p (N ω) * (R K (p.1, p.2.1) q (N ω)
          + w p.2.2 ^ θ * Z (p.1, p.2.1) q (N ω) ^ θ * Bf (K + 1) (p.1, p.2.1) (N ω))) ∂P
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        = ∫⁻ ω, ∫⁻ p, markInd T p * (Lk q' p (N ω) * (R K (p.1, p.2.1) q (N ω)
          + w p.2.2 ^ θ * Z (p.1, p.2.1) q (N ω) ^ θ * Bf (K + 1) (p.1, p.2.1) (N ω)))
          ∂((volume : Measure ℝ).prod (lam.prod ν)) ∂P :=
      lintegral_lintegral_swap (f := fun (p : Atom X) (ω : Ω) =>
        markInd T p * (Lk q' p (N ω) * (R K (p.1, p.2.1) q (N ω)
          + w p.2.2 ^ θ * Z (p.1, p.2.1) q (N ω) ^ θ * Bf (K + 1) (p.1, p.2.1) (N ω))))
        hjoint.aemeasurable
    have hΨ' : Measurable fun ω : Ω => E * S q' (N ω) * S q (N ω) ^ θ :=
      ((hSq q').const_mul E).mul ((hSq q).pow_const θ)
    rw [hsw, ← lintegral_add_left hΨ']
    refine lintegral_mono fun ω => ?_
    rw [lintegral_markInd_mul hT]
    have hdet := RK_step ρ w t₀ g (ν := ν.restrict T) hρ hw hg cs hcl hC h0 ((N ω).restrict A) K
      q' q hq'
    rw [← hκ] at hdet
    refine (le_of_eq ?_).trans (hdet.trans (le_of_eq ?_))
    · rw [hE, hSd, hLk, hR, hZ, hBf]
      beta_reduce
      rw [mul_assoc]
      congr 1
      refine lintegral_congr fun p => ?_
      rw [RK_self ρ w t₀ g cs h0 κ ((N ω).restrict A) K (p.1, p.2.1)]
    · rw [hR]

/-- **Moment bound with a random first configuration.**  Let no atom of `A` have its mark in
`T`.  If the atoms of `N` with marks in `T` and times after `t₀` satisfy the Mecke equation
under `P`, with intensity `ds lam(dy) ν(dz)` and `∫_T w dν = cl`, then
`E[sol (cs + cl) (N|_A + N|_T)(q)^{1+θ}] ≤ E[sup_K BK K (N|_A)(q)]`, `κ = ∫_T w^{1+θ} dν`. -/
theorem lintegral_sol_restrict_add_rpow_le [SFinite P] {A : Set (Atom X)}
    (hA : MeasurableSet A) {T : Set ℝ} (hT : MeasurableSet T) (hAT : ∀ p ∈ A, p.2.2 ∉ T)
    (hM : MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z in T, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ^ (1 + θ) ∂P
      ≤ ∫⁻ ω, ⨆ K, BK ρ w t₀ g lam cs θ (∫⁻ z in T, w z ^ (1 + θ) ∂ν) ((N ω).restrict A) K q
          ∂P := by
  have hS : MeasurableSet (markSet (X := X) T) := measurableSet_markSet hT
  have hU : Measurable fun ω : Ω =>
      sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q := by
    have h := (measurable_sol_restrict_add (N := N) ρ w t₀ g hρ.measurable hw hg.measurable
      (cs + cl) hA hS).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hLk : ∀ K, Measurable fun ω : Ω =>
      solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q
        * sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ^ θ :=
    fun K => by
      have h := (measurable_solL_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs cl
        hA hS K).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
      exact h.mul (hU.pow_const θ)
  have e : ∀ ω, sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q
        ^ (1 + θ)
      ≤ ⨆ K, solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q
        * sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ^ θ := by
    intro ω
    rw [← mul_rpow_self _ h0.le, ← ENNReal.iSup_mul]
    exact mul_le_mul'
      (sol_add_le_iSup_solL ρ w t₀ g hρ.measurable hw hg.measurable cs cl _ _ q) le_rfl
  refine (lintegral_mono e).trans ?_
  rw [lintegral_iSup hLk (monotone_nat_of_le_succ fun K ω =>
    mul_le_mul' (solL_le_succ ρ w t₀ g cs cl _ _ K q) le_rfl)]
  refine iSup_le fun K => ?_
  refine (lintegral_solL_mul_sol_restrict_rpow_le ρ w t₀ g hA hT hAT hρ hw hg cs hcl hC h0 h1 K P
    hM q q hq le_rfl).trans (lintegral_mono fun ω => ?_)
  rw [RK_self ρ w t₀ g cs h0 _ _ K q]
  exact le_iSup (fun K => BK ρ w t₀ g lam cs θ (∫⁻ z in T, w z ^ (1 + θ) ∂ν)
    ((N ω).restrict A) K q) (K + 1)

end Random

end StablePAM

#print axioms StablePAM.lintegral_mul_rpow_le_of_weighted_le
#print axioms StablePAM.RK_step
#print axioms StablePAM.lintegral_sol_restrict_add_rpow_le
