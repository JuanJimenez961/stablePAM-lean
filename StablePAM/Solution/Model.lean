/-
The cut-off solutions of the parabolic Anderson model with `α`-stable Lévy noise
(Sections 2.1 and 2.2 of the manuscript).

Setting.  `N` is a random measure on `ℝ × ℝ^d × ℝ` (time, position, mark) that satisfies the
Mecke equation with intensity `dr dy ν_α(dz)`, `ν_α(dz) = α z^{-1-α} dz` on `(0, ∞)`.
Such an `N` exists: `exists_poisson`.

For cut-offs `0 < a ≤ b`:
* `cutoffSol α β a b m (r, x)` is the series (2.4) for `u_{(a,b]}(r, x)`, evaluated at the
  configuration `m`;
* `cutoffSolTop α β a m (r, x)` is the series for `u_{(a,∞)}(r, x)`;
* `cutoffKernel α β a b m s y (t, x)` is the series (2.11) for `𝒵_{(a,b]}(s, y; t, x)`.

Results: measurability, `E u_I = 1`, `E 𝒵_I = ρ`, almost sure finiteness, the mild equations
(2.2) and (2.9), and Lemma 2.1.
-/
import StablePAM.Solution.Cutoff
import StablePAM.Solution.HeatKernel
import StablePAM.Solution.Levy
import PoissonRM.SigmaFinite

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {d : ℕ}

/-- The intensity `dr dy ν_α(dz)` on `ℝ × ℝ^d × ℝ`. -/
noncomputable def intensity (d : ℕ) (α : ℝ) : Measure (Atom (Fin d → ℝ)) :=
  (volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))

instance (d : ℕ) (α : ℝ) : SFinite (intensity d α) := by
  unfold intensity
  infer_instance

/-- **Existence of the noise.** There is a probability space with a random measure `N` on
`ℝ × ℝ^d × ℝ` that satisfies the Mecke equation with intensity `dr dy ν_α(dz)`. -/
theorem exists_poisson (d : ℕ) (α : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin d → ℝ))),
      IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity d α) :=
  exists_satisfiesMecke (intensity d α)

/-- The cut-off solution `u_{(a,b]}(r, x)`: the series (2.4), at the configuration `m`. -/
noncomputable def cutoffSol (α β a b : ℝ) (m : Measure (Atom (Fin d → ℝ)))
    (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  sol heat (weight β a b) 0 (fun _ => 1) (mass α β a b) m q

/-- The cut-off solution `u_{(a,∞)}(r, x)`, at the configuration `m`. -/
noncomputable def cutoffSolTop (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ)))
    (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  sol heat (weightTop β a) 0 (fun _ => 1) (massTop α β a) m q

/-- The point-to-point partition function `𝒵_{(a,b]}(s, y; t, x)`: the series (2.11), at the
configuration `m`. -/
noncomputable def cutoffKernel (α β a b : ℝ) (m : Measure (Atom (Fin d → ℝ))) (s : ℝ)
    (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  sol heat (weight β a b) s (fun q' => heat (q'.1 - s) q'.2 y) (mass α β a b) m q

/-- `(t, x) ↦ ρ_{t-s}(x - y)` is propagated by the heat kernel after time `s`. -/
theorem isHarmonic_heat (s : ℝ) (y : Fin d → ℝ) :
    IsHarmonic (heat (d := d)) (volume : Measure (Fin d → ℝ)) s
      fun q' => heat (q'.1 - s) q'.2 y where
  measurable := by
    have h := (measurable_heat (d := d)).comp
      (by fun_prop : Measurable fun q' : ℝ × (Fin d → ℝ) => (q'.1 - s, q'.2, y))
    exact h
  lintegral_eq s' r x hs hsr := by
    have h := heat_chapman_kolmogorov (sub_pos.mpr hsr) (sub_pos.mpr hs) x y
    have e : r - s' + (s' - s) = r - s := by ring
    rw [e] at h
    exact h

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b : ℝ}

/-! ### The cut-off solution `u_{(a,b]}` -/

omit [IsProbabilityMeasure P] in
/-- `u_{(a,b]}(r, x)` is jointly measurable in `(r, x, ω)`. -/
theorem measurable_cutoffSol :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => cutoffSol α β a b (N u.2) u.1 :=
  measurable_sol_kernel heat (weight β a b) 0 (fun _ => 1) measurable_heat
    (measurable_weight β a b) measurable_const _ N

/-- `E[u_{(a,b]}(r, x)] = 1`. -/
theorem lintegral_cutoffSol (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∫⁻ ω, cutoffSol α β a b (N ω) (r, x) ∂P = 1 :=
  lintegral_sol heat (weight β a b) 0 (fun _ => 1) hM isTransitionDensity_heat
    (measurable_weight β a b) (isHarmonic_one 0) (mass_nonneg hα hβ ha hab)
    (lintegral_weight hα hβ ha hab) (r, x) hr

/-- `u_{(a,b]}(r, x) < ∞` almost surely. -/
theorem ae_cutoffSol_lt_top (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, cutoffSol α β a b (N ω) (r, x) < ∞ :=
  ae_sol_lt_top heat (weight β a b) 0 (fun _ => 1) hM isTransitionDensity_heat
    (measurable_weight β a b) (isHarmonic_one 0) (mass_nonneg hα hβ ha hab)
    (lintegral_weight hα hβ ha hab) (r, x) hr ENNReal.one_ne_top

/-- **Mild equation (2.2)** for `u_{(a,b]}`, at every s-finite configuration `m`:
`u(r,x) + m_I ∫_0^r ∫ ρ_{r-s}(x-y) u(s,y) dy ds = 1 + ∫ 1_{0<s<r} β z 1_I(z) ρ_{r-s}(x-y) u(s,y) m(ds,dy,dz)`.
The compensator of the noise is on the left-hand side, so that both sides are in `[0, ∞]`. -/
theorem cutoffSol_mild (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b)
    (m : Measure (Atom (Fin d → ℝ))) [SFinite m] {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    cutoffSol α β a b m (r, x) + ENNReal.ofReal (mass α β a b) *
        ∫⁻ s in Ioo 0 r, ∫⁻ y, heat (r - s) x y * cutoffSol α β a b m (s, y)
      = 1 + ∫⁻ p, link heat (weight β a b) 0 (r, x) p * cutoffSol α β a b m (p.1, p.2.1) ∂m :=
  sol_mild heat (weight β a b) 0 (fun _ => 1) isTransitionDensity_heat (measurable_weight β a b)
    (isHarmonic_one 0) m (mass_nonneg hα hβ ha hab) (r, x) hr

/-! ### The cut-off solution `u_{(a,∞)}` -/

omit [IsProbabilityMeasure P] in
theorem measurable_cutoffSolTop :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => cutoffSolTop α β a (N u.2) u.1 :=
  measurable_sol_kernel heat (weightTop β a) 0 (fun _ => 1) measurable_heat
    (measurable_weightTop β a) measurable_const _ N

/-- `E[u_{(a,∞)}(r, x)] = 1`. -/
theorem lintegral_cutoffSolTop (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∫⁻ ω, cutoffSolTop α β a (N ω) (r, x) ∂P = 1 :=
  lintegral_sol heat (weightTop β a) 0 (fun _ => 1) hM isTransitionDensity_heat
    (measurable_weightTop β a) (isHarmonic_one 0) (massTop_nonneg hα hβ ha)
    (lintegral_weightTop hα hβ ha) (r, x) hr

/-- **Mild equation** for `u_{(a,∞)}`. -/
theorem cutoffSolTop_mild (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a)
    (m : Measure (Atom (Fin d → ℝ))) [SFinite m] {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    cutoffSolTop α β a m (r, x) + ENNReal.ofReal (massTop α β a) *
        ∫⁻ s in Ioo 0 r, ∫⁻ y, heat (r - s) x y * cutoffSolTop α β a m (s, y)
      = 1 + ∫⁻ p, link heat (weightTop β a) 0 (r, x) p * cutoffSolTop α β a m (p.1, p.2.1) ∂m :=
  sol_mild heat (weightTop β a) 0 (fun _ => 1) isTransitionDensity_heat (measurable_weightTop β a)
    (isHarmonic_one 0) m (massTop_nonneg hα hβ ha) (r, x) hr

/-! ### Lemma 2.1: removal of the marks larger than `b` -/

/-- **Lemma 2.1, first inequality.** `u_{(a,∞)}(r,x) ≥ e^{-r m_{(b,∞)}} u_{(a,b]}(r,x)`, at every
configuration. -/
theorem cutoffSolTop_ge (m : Measure (Atom (Fin d → ℝ))) (r : ℝ) (x : Fin d → ℝ) :
    ENNReal.ofReal (Real.exp (-(massTop α β b * r))) * cutoffSol α β a b m (r, x)
      ≤ cutoffSolTop α β a m (r, x) := by
  have h := sol_ge heat 0 (fun _ => (1 : ℝ≥0∞)) (weight_le_weightTop β a b) (mass α β a b)
    (massTop α β a) m (r, x)
  have e : (massTop α β a - mass α β a b) * (r - 0) = massTop α β b * r := by
    rw [← mass_add_massTop α β a b]
    ring
  simp only [e] at h
  exact h

/-- **Lemma 2.1, inequality (2.5).**
`E|u_{(a,∞)}(r,x) - u_{(a,b]}(r,x)| ≤ 2 (1 - e^{-r m_{(b,∞)}})`. The absolute value is written
as the sum of the two truncated differences in `[0, ∞]`. -/
theorem lintegral_cutoffSolTop_sub_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∫⁻ ω, ((cutoffSolTop α β a (N ω) (r, x) - cutoffSol α β a b (N ω) (r, x))
        + (cutoffSol α β a b (N ω) (r, x) - cutoffSolTop α β a (N ω) (r, x))) ∂P
      ≤ 2 * ENNReal.ofReal (1 - Real.exp (-(massTop α β b * r))) := by
  have hb : 0 < b := ha.trans_le hab
  have hle : mass α β a b ≤ massTop α β a := by
    have h0 := massTop_nonneg hα hβ hb
    have h1 := mass_add_massTop α β a b
    linarith
  have h := lintegral_sol_sub_le heat 0 (fun _ => (1 : ℝ≥0∞)) hM isTransitionDensity_heat
    (measurable_weight β a b) (measurable_weightTop β a) (weight_le_weightTop β a b)
    (isHarmonic_one 0) (mass_nonneg hα hβ ha hab) hle (lintegral_weight hα hβ ha hab)
    (lintegral_weightTop hα hβ ha) (r, x) hr ENNReal.one_ne_top
  have e : (massTop α β a - mass α β a b) * (r - 0) = massTop α β b * r := by
    rw [← mass_add_massTop α β a b]
    ring
  simp only [e, mul_one] at h
  exact h

/-- **Lemma 2.1, last inequality.**
`E|u_{(a,∞)}(r,x) - u_{(a,b]}(r,x)| ≤ 2αβ r b^{1-α} / (α-1)`. -/
theorem lintegral_cutoffSolTop_sub_le' (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∫⁻ ω, ((cutoffSolTop α β a (N ω) (r, x) - cutoffSol α β a b (N ω) (r, x))
        + (cutoffSol α β a b (N ω) (r, x) - cutoffSolTop α β a (N ω) (r, x))) ∂P
      ≤ ENNReal.ofReal (2 * α * β * r / (α - 1) * b ^ (1 - α)) := by
  refine (lintegral_cutoffSolTop_sub_le hM hα hβ ha hab hr x).trans ?_
  have h1 : 1 - Real.exp (-(massTop α β b * r)) ≤ massTop α β b * r := by
    have := Real.add_one_le_exp (-(massTop α β b * r))
    linarith
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * (1 - Real.exp (-(massTop α β b * r))) ≤ 2 * (massTop α β b * r) := by linarith
    _ = 2 * α * β * r / (α - 1) * b ^ (1 - α) := by
        unfold massTop
        ring

/-- For finite `x, y ∈ [0, ∞]`, `|x - y|` is the sum of the two truncated differences. -/
lemma abs_toReal_sub_toReal {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    |x.toReal - y.toReal| = ((x - y) + (y - x)).toReal := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, ENNReal.toReal_sub_of_le h hy,
      abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hy h))]
    ring
  · rw [tsub_eq_zero_of_le h, add_zero, ENNReal.toReal_sub_of_le h hx,
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hx h))]

/-- **Lemma 2.1, inequality (2.5), for the real-valued fields.**
`E|u_{(a,∞)}(r,x) - u_{(a,b]}(r,x)| ≤ 2αβ r b^{1-α} / (α-1)`. -/
theorem integral_abs_cutoffSolTop_sub_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∫ ω, |(cutoffSolTop α β a (N ω) (r, x)).toReal - (cutoffSol α β a b (N ω) (r, x)).toReal| ∂P
      ≤ 2 * α * β * r / (α - 1) * b ^ (1 - α) := by
  have hb : 0 < b := ha.trans_le hab
  have hB : 0 ≤ 2 * α * β * r / (α - 1) * b ^ (1 - α) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hβ) hr) (by linarith))
      (Real.rpow_nonneg hb.le _)
  have hm₁ : Measurable fun ω : Ω => cutoffSol α β a b (N ω) (r, x) := by
    have h := (measurable_cutoffSol (d := d) (N := N) (α := α) (β := β) (a := a) (b := b)).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((r, x), ω))
    exact h
  have hm₂ : Measurable fun ω : Ω => cutoffSolTop α β a (N ω) (r, x) := by
    have h := (measurable_cutoffSolTop (d := d) (N := N) (α := α) (β := β) (a := a)).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((r, x), ω))
    exact h
  have hf₁ : ∀ᵐ ω ∂P, cutoffSol α β a b (N ω) (r, x) < ∞ :=
    ae_cutoffSol_lt_top hM hα hβ ha hab hr x
  have hf₂ : ∀ᵐ ω ∂P, cutoffSolTop α β a (N ω) (r, x) < ∞ :=
    ae_lt_top hm₂ (by rw [lintegral_cutoffSolTop hM hα hβ ha hr x]; exact ENNReal.one_ne_top)
  have hD : Measurable fun ω : Ω =>
      (cutoffSolTop α β a (N ω) (r, x) - cutoffSol α β a b (N ω) (r, x))
        + (cutoffSol α β a b (N ω) (r, x) - cutoffSolTop α β a (N ω) (r, x)) :=
    (hm₂.sub hm₁).add (hm₁.sub hm₂)
  have hle := lintegral_cutoffSolTop_sub_le' hM hα hβ ha hab hr x
  have hae : (fun ω => |(cutoffSolTop α β a (N ω) (r, x)).toReal
        - (cutoffSol α β a b (N ω) (r, x)).toReal|)
      =ᵐ[P] fun ω => ((cutoffSolTop α β a (N ω) (r, x) - cutoffSol α β a b (N ω) (r, x))
        + (cutoffSol α β a b (N ω) (r, x) - cutoffSolTop α β a (N ω) (r, x))).toReal := by
    filter_upwards [hf₁, hf₂] with ω h1 h2
    exact abs_toReal_sub_toReal h2.ne h1.ne
  have hDfin : ∀ᵐ ω ∂P, (cutoffSolTop α β a (N ω) (r, x) - cutoffSol α β a b (N ω) (r, x))
        + (cutoffSol α β a b (N ω) (r, x) - cutoffSolTop α β a (N ω) (r, x)) < ∞ :=
    ae_lt_top hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  rw [integral_congr_ae hae, integral_toReal hD.aemeasurable hDfin]
  calc (∫⁻ ω, ((cutoffSolTop α β a (N ω) (r, x) - cutoffSol α β a b (N ω) (r, x))
          + (cutoffSol α β a b (N ω) (r, x) - cutoffSolTop α β a (N ω) (r, x))) ∂P).toReal
      ≤ (ENNReal.ofReal (2 * α * β * r / (α - 1) * b ^ (1 - α))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 2 * α * β * r / (α - 1) * b ^ (1 - α) := ENNReal.toReal_ofReal hB

/-! ### The point-to-point partition function `𝒵_{(a,b]}` -/

omit [IsProbabilityMeasure P] in
theorem measurable_cutoffKernel (s : ℝ) (y : Fin d → ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => cutoffKernel α β a b (N u.2) s y u.1 :=
  measurable_sol_kernel heat (weight β a b) s _ measurable_heat
    (measurable_weight β a b) (isHarmonic_heat s y).measurable _ N

/-- **(2.12)** `E[𝒵_{(a,b]}(s, y; t, x)] = ρ_{t-s}(x - y)`. -/
theorem lintegral_cutoffKernel (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {s t : ℝ} (hst : s ≤ t) (x y : Fin d → ℝ) :
    ∫⁻ ω, cutoffKernel α β a b (N ω) s y (t, x) ∂P = heat (t - s) x y :=
  lintegral_sol heat (weight β a b) s _ hM isTransitionDensity_heat
    (measurable_weight β a b) (isHarmonic_heat s y) (mass_nonneg hα hβ ha hab)
    (lintegral_weight hα hβ ha hab) (t, x) hst

/-- **Mild equation (2.9)** for `𝒵_{(a,b]}(s, y; ·, ·)`, at every s-finite configuration. -/
theorem cutoffKernel_mild (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b)
    (m : Measure (Atom (Fin d → ℝ))) [SFinite m] {s t : ℝ} (hst : s ≤ t) (x y : Fin d → ℝ) :
    cutoffKernel α β a b m s y (t, x) + ENNReal.ofReal (mass α β a b) *
        ∫⁻ r in Ioo s t, ∫⁻ w, heat (t - r) x w * cutoffKernel α β a b m s y (r, w)
      = heat (t - s) x y
        + ∫⁻ p, link heat (weight β a b) s (t, x) p * cutoffKernel α β a b m s y (p.1, p.2.1) ∂m :=
  sol_mild heat (weight β a b) s _ isTransitionDensity_heat (measurable_weight β a b)
    (isHarmonic_heat s y) m (mass_nonneg hα hβ ha hab) (t, x) hst

end Poisson

/-! ### Summary -/

/-- **Existence of the cut-off solution (Section 2.1).** For `α > 1`, `β ≥ 0` and `0 < a ≤ b`
there are a probability space `(Ω, P)` and a random measure `N` on `ℝ × ℝ^d × ℝ` that satisfies
the Mecke equation with intensity `dr dy ν_α(dz)`, such that the field
`u_{(a,b]}(r, x) = cutoffSol α β a b (N ω) (r, x)` is jointly measurable, has mean one, is
finite almost surely, and satisfies the mild equation (2.2) for every `ω`. -/
theorem exists_cutoffSol (d : ℕ) {α β a b : ℝ} (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin d → ℝ))),
      IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity d α) ∧
      (Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => cutoffSol α β a b (N u.2) u.1) ∧
      (∀ r x, 0 ≤ r → ∫⁻ ω, cutoffSol α β a b (N ω) (r, x) ∂P = 1) ∧
      (∀ r x, 0 ≤ r → ∀ᵐ ω ∂P, cutoffSol α β a b (N ω) (r, x) < ∞) ∧
      (∀ ω r x, 0 ≤ r →
        cutoffSol α β a b (N ω) (r, x) + ENNReal.ofReal (mass α β a b) *
            ∫⁻ s in Ioo 0 r, ∫⁻ y, heat (r - s) x y * cutoffSol α β a b (N ω) (s, y)
          = 1 + ∫⁻ p, link heat (weight β a b) 0 (r, x) p
              * cutoffSol α β a b (N ω) (p.1, p.2.1) ∂(N ω)) := by
  obtain ⟨Ω, mΩ, P, N, hP, hN, hM⟩ := exists_poisson d α
  exact ⟨Ω, mΩ, P, N, hP, hN, hM, measurable_cutoffSol,
    fun r x hr => lintegral_cutoffSol hM hα hβ ha hab hr x,
    fun r x hr => ae_cutoffSol_lt_top hM hα hβ ha hab hr x,
    fun ω r x hr => cutoffSol_mild hα hβ ha hab (N ω) hr x⟩

end StablePAM

#print axioms StablePAM.exists_cutoffSol
#print axioms StablePAM.integral_abs_cutoffSolTop_sub_le
#print axioms StablePAM.lintegral_cutoffKernel
#print axioms StablePAM.cutoffKernel_mild
