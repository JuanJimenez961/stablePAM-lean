/-
Moment bound for the cut-off solutions with bounded jumps.

For `α < p < 2` with `d (p - 1) / 2 < 1` (that is, `p < min(2, 1 + 2/d)`), `0 < a ≤ b` and
`r ≥ 0`,

    E[u_{(a,b]}(r,x)^p] ≤ 2 exp(λ r),      λ = cutoffRate d α β b p,

and `λ` does not depend on the lower cut-off `a` (`lintegral_cutoffSol_rpow_le`).

This is the abstract bound `lintegral_sol_rpow_le` of `Spine.lean` with
* `ρ_t(x - y)^θ ≤ t^{-dθ/2}` for the heat kernel (`heat_rpow_le`), `θ = p - 1`;
* `κ = β^p ∫_{(a,b]} z^p ν_α(dz) ≤ α β^p b^{p-α} / (p - α)` (`lintegral_weight_rpow_le`);
* `b(t) = 2 e^{λ t}`, for which `1 + κ ∫_0^t (t - r)^{-dθ/2} b(r) dr ≤ b(t)` because
  `∫_0^∞ s^{-ϑ} e^{-λ s} ds = Γ(1 - ϑ) λ^{ϑ - 1}` (`lintegral_Ioo_rpow_mul_exp_le`).

The general form, for any measure of the marks and any weight, is `lintegral_sol_heat_rpow_le`.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import StablePAM.Moments.Spine
import StablePAM.Solution.Model

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {d : ℕ}

/-! ### The heat kernel is bounded by `t^{-d/2}` -/

lemma heat1_le (t u : ℝ) : heat1 t u ≤ (√t)⁻¹ := by
  unfold heat1
  rcases le_or_gt t 0 with ht | ht
  · have h1 : √(2 * Real.pi * t) = 0 :=
      Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
    have h2 : (√(2 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (2 * t)) = 0 := by simp [h1]
    rw [h2]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · have h1 : (√(2 * Real.pi * t))⁻¹ ≤ (√t)⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.mpr ht)
      apply Real.sqrt_le_sqrt
      nlinarith [Real.two_le_pi]
    have h2 : Real.exp (-u ^ 2 / (2 * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) (by linarith)
    calc (√(2 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (2 * t))
        ≤ (√t)⁻¹ * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (√t)⁻¹ := mul_one _

/-- `ρ_t(x - y)^θ ≤ t^{-dθ/2}`. -/
lemma heat_rpow_le {θ : ℝ} (h0 : 0 ≤ θ) {t : ℝ} (ht : 0 < t) (x y : Fin d → ℝ) :
    heat t x y ^ θ ≤ ENNReal.ofReal (t ^ (-((d : ℝ) * θ / 2))) := by
  have h1 : ∏ i, heat1 t (x i - y i) ≤ (√t)⁻¹ ^ d := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin d => heat1 t (x i - y i))
      (g := fun _ => (√t)⁻¹) (fun i _ => heat1_nonneg _ _) (fun i _ => heat1_le t _)
    simpa using h
  have h2 : ((√t)⁻¹ ^ d) ^ θ = t ^ (-((d : ℝ) * θ / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le]
    congr 1
    ring
  unfold heat
  calc ENNReal.ofReal (∏ i, heat1 t (x i - y i)) ^ θ
      ≤ ENNReal.ofReal ((√t)⁻¹ ^ d) ^ θ :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) h0
    _ = ENNReal.ofReal (((√t)⁻¹ ^ d) ^ θ) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) h0
    _ = _ := by rw [h2]

/-! ### The function `b(t) = 2 e^{λ t}` -/

/-- `∫_0^t (t - r)^{-ϑ} 2 e^{λ r} dr ≤ 2 e^{λ t} λ^{ϑ - 1} Γ(1 - ϑ)`. -/
lemma lintegral_Ioo_rpow_mul_exp_le {ϑ lam : ℝ} (hϑ : ϑ < 1) (hlam : 0 < lam) (t : ℝ) :
    ∫⁻ r in Ioo 0 t, ENNReal.ofReal ((t - r) ^ (-ϑ)) * ENNReal.ofReal (2 * Real.exp (lam * r))
      ≤ ENNReal.ofReal
        (2 * Real.exp (lam * t) * ((1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ))) := by
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - ϑ) (r := lam) (by linarith) hlam
  have hpos : 0 < (1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  have hI : IntegrableOn (fun s : ℝ => s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hint]; exact hpos.ne')
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ≥0∞, F = fun s => (Ioo 0 t).indicator
      (fun s => ENNReal.ofReal (s ^ (1 - ϑ - 1) * Real.exp (-(lam * s)))) s := ⟨_, rfl⟩
  have hhm : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const _).mul (by fun_prop : Measurable fun s : ℝ => Real.exp (-(lam * s))))
  have hFm : Measurable F := by
    rw [hF]
    exact hhm.indicator measurableSet_Ioo
  have e : ∀ r ∈ Ioo 0 t,
      ENNReal.ofReal ((t - r) ^ (-ϑ)) * ENNReal.ofReal (2 * Real.exp (lam * r))
        = ENNReal.ofReal (2 * Real.exp (lam * t)) * F (t - r) := by
    intro r hr
    have hmem : t - r ∈ Ioo 0 t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp only [hF]
    rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (Real.rpow_nonneg hmem.1.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : Real.exp (lam * r) = Real.exp (lam * t) * Real.exp (-(lam * (t - r))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, show 1 - ϑ - 1 = -ϑ by ring]
    ring
  calc ∫⁻ r in Ioo 0 t, ENNReal.ofReal ((t - r) ^ (-ϑ)) * ENNReal.ofReal (2 * Real.exp (lam * r))
      = ∫⁻ r in Ioo 0 t, ENNReal.ofReal (2 * Real.exp (lam * t)) * F (t - r) :=
        setLIntegral_congr_fun measurableSet_Ioo e
    _ ≤ ∫⁻ r, ENNReal.ofReal (2 * Real.exp (lam * t)) * F (t - r) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * Real.exp (lam * t)) * ∫⁻ r, F (t - r) :=
        lintegral_const_mul _ (hFm.comp (measurable_const.sub measurable_id))
    _ = ENNReal.ofReal (2 * Real.exp (lam * t)) * ∫⁻ s, F s := by
        rw [(Measure.measurePreserving_sub_left volume t).lintegral_comp hFm]
    _ = ENNReal.ofReal (2 * Real.exp (lam * t))
          * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) := by
        rw [hF, lintegral_indicator measurableSet_Ioo]
    _ ≤ ENNReal.ofReal (2 * Real.exp (lam * t))
          * ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) :=
        mul_le_mul' le_rfl (lintegral_mono_set Ioo_subset_Ioi_self)
    _ = ENNReal.ofReal (2 * Real.exp (lam * t))
          * ENNReal.ofReal (∫ s in Ioi 0, s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs =>
            mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le))]
    _ = _ := by rw [hint, ← ENNReal.ofReal_mul (by positivity)]

/-- The rate `λ` of the moment bound: `λ = (2 K Γ(1 - ϑ) + 1)^{1/(1 - ϑ)}`, `ϑ = dθ/2`. -/
noncomputable def momentRate (d : ℕ) (θ K : ℝ) : ℝ :=
  (2 * K * Real.Gamma (1 - (d : ℝ) * θ / 2) + 1) ^ (1 / (1 - (d : ℝ) * θ / 2))

lemma momentRate_pos {θ K : ℝ} (hK : 0 ≤ K) (hd : (d : ℝ) * θ / 2 < 1) :
    0 < momentRate d θ K := by
  have hΓ : 0 < Real.Gamma (1 - (d : ℝ) * θ / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `2 K λ^{ϑ - 1} Γ(1 - ϑ) ≤ 1`. -/
lemma momentRate_spec {θ K : ℝ} (hK : 0 ≤ K) (hd : (d : ℝ) * θ / 2 < 1) :
    2 * K * ((1 / momentRate d θ K) ^ (1 - (d : ℝ) * θ / 2)
      * Real.Gamma (1 - (d : ℝ) * θ / 2)) ≤ 1 := by
  have hΓ : 0 < Real.Gamma (1 - (d : ℝ) * θ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hB : 0 < 2 * K * Real.Gamma (1 - (d : ℝ) * θ / 2) + 1 := by positivity
  have h1 : (1 / momentRate d θ K) ^ (1 - (d : ℝ) * θ / 2)
      = 1 / (2 * K * Real.Gamma (1 - (d : ℝ) * θ / 2) + 1) := by
    unfold momentRate
    rw [one_div, Real.inv_rpow (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le,
      one_div_mul_cancel (by linarith : (1 - (d : ℝ) * θ / 2) ≠ 0), Real.rpow_one, one_div]
  rw [h1]
  have h2 : 2 * K * (1 / (2 * K * Real.Gamma (1 - (d : ℝ) * θ / 2) + 1)
        * Real.Gamma (1 - (d : ℝ) * θ / 2))
      = 2 * K * Real.Gamma (1 - (d : ℝ) * θ / 2)
        / (2 * K * Real.Gamma (1 - (d : ℝ) * θ / 2) + 1) := by
    field_simp
  rw [h2]
  exact (div_le_one hB).mpr (by linarith)

/-! ### The moment bound for the heat kernel -/

/-- **Moment bound, general weight.**  Let `N` satisfy the Mecke equation with intensity
`dr dy ν'(dz)`, `∫ w dν' = c` and `∫ w^{1+θ} dν' ≤ K`, with `0 < θ < 1` and `dθ/2 < 1`.  Then
`E[sol(r,x)^{1+θ}] ≤ 2 exp(λ r)` with `λ = momentRate d θ K`. -/
theorem lintegral_sol_heat_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {ν' : Measure ℝ} [SFinite ν']
    (hM : SatisfiesMecke N P
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod ν')))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {c : ℝ} (hc : 0 ≤ c)
    (hC : ∫⁻ z, w z ∂ν' = ENNReal.ofReal c) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hd : (d : ℝ) * θ / 2 < 1) {K : ℝ} (hK : 0 ≤ K)
    (hκ : ∫⁻ z, w z ^ (1 + θ) ∂ν' ≤ ENNReal.ofReal K) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, sol heat w 0 (fun _ => 1) c (N ω) q ^ (1 + θ) ∂P
      ≤ ENNReal.ofReal (2 * Real.exp (momentRate d θ K * q.1)) := by
  have hlam : 0 < momentRate d θ K := momentRate_pos hK hd
  have hDm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-((d : ℝ) * θ / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  refine lintegral_sol_rpow_le heat w 0 (fun _ => 1) hM isTransitionDensity_heat hw
    (isHarmonic_one 0) (fun _ => le_rfl) hc hC h0 h1
    (Dθ := fun t => ENNReal.ofReal (t ^ (-((d : ℝ) * θ / 2))))
    (b := fun t => ENNReal.ofReal (2 * Real.exp (momentRate d θ K * t)))
    hDm (by fun_prop) (fun t x y ht => heat_rpow_le h0.le ht x y) ?_ q hq
  intro t ht
  have hI := lintegral_Ioo_rpow_mul_exp_le (ϑ := (d : ℝ) * θ / 2) hd hlam t
  have hΓ : 0 < Real.Gamma (1 - (d : ℝ) * θ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hR : 0 ≤ (1 / momentRate d θ K) ^ (1 - (d : ℝ) * θ / 2)
      * Real.Gamma (1 - (d : ℝ) * θ / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hΓ.le
  have hE : 1 ≤ Real.exp (momentRate d θ K * t) := Real.one_le_exp (mul_nonneg hlam.le ht)
  have hs := momentRate_spec (d := d) hK hd
  have hX : 0 ≤ 2 * Real.exp (momentRate d θ K * t)
      * ((1 / momentRate d θ K) ^ (1 - (d : ℝ) * θ / 2)
        * Real.Gamma (1 - (d : ℝ) * θ / 2)) := by positivity
  refine (add_le_add le_rfl (mul_le_mul' hκ hI)).trans ?_
  rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg hK hX)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : K * (2 * Real.exp (momentRate d θ K * t)
        * ((1 / momentRate d θ K) ^ (1 - (d : ℝ) * θ / 2)
          * Real.Gamma (1 - (d : ℝ) * θ / 2)))
      = Real.exp (momentRate d θ K * t) * (2 * K
        * ((1 / momentRate d θ K) ^ (1 - (d : ℝ) * θ / 2)
          * Real.Gamma (1 - (d : ℝ) * θ / 2))) := by ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ Real.exp (momentRate d θ K * t))]

/-! ### The weight `β z 1_{(a,b]}(z)` -/

/-- Integration of `C z^p 1_I(z)` against `ν_α`, for `I ⊆ (0, ∞)`. -/
lemma lintegral_indicator_rpow_levyMeasure {α : ℝ} (hα : 0 ≤ α) (C p : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0) :
    ∫⁻ z, I.indicator (fun z => ENNReal.ofReal (C * z ^ p)) z ∂(levyMeasure α)
      = ∫⁻ z in I, ENNReal.ofReal (α * C * z ^ (p - 1 - α)) := by
  have hdens : Measurable fun z : ℝ => ENNReal.ofReal (α * z ^ (-1 - α)) := by fun_prop
  have hind : Measurable (I.indicator fun z : ℝ => ENNReal.ofReal (C * z ^ p)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const p).const_mul C)).indicator hI
  unfold levyMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hind]
  have e : ∀ z : ℝ, ((fun z => ENNReal.ofReal (α * z ^ (-1 - α)))
        * I.indicator fun z => ENNReal.ofReal (C * z ^ p)) z
      = I.indicator (fun z => ENNReal.ofReal (α * C * z ^ (p - 1 - α))) z := by
    intro z
    by_cases hz : z ∈ I
    · have hz0 : 0 < z := hI0 hz
      simp only [Pi.mul_apply, indicator_of_mem hz]
      rw [← ENNReal.ofReal_mul (mul_nonneg hα (Real.rpow_nonneg hz0.le _))]
      congr 1
      have h1 : z ^ (p - 1 - α) = z ^ (-1 - α) * z ^ p := by
        rw [← Real.rpow_add hz0]
        congr 1
        ring
      rw [h1]
      ring
    · simp only [Pi.mul_apply, indicator_of_notMem hz, mul_zero]
  simp_rw [e]
  rw [lintegral_indicator hI, Measure.restrict_restrict hI, inter_eq_left.mpr hI0]

lemma weight_rpow {β a b : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) {p : ℝ} (hp : 0 < p) (z : ℝ) :
    weight β a b z ^ p = (Ioc a b).indicator (fun z => ENNReal.ofReal (β ^ p * z ^ p)) z := by
  unfold weight
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz, indicator_of_mem hz,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hβ (ha.trans hz.1.le)) hp.le,
      Real.mul_rpow hβ (ha.trans hz.1.le)]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hp]

/-- `β^p ∫_{(a,b]} z^p ν_α(dz) ≤ α β^p b^{p-α} / (p - α)` for `p > α`. -/
theorem lintegral_weight_rpow_le {α β a b p : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hp : α < p) :
    ∫⁻ z, weight β a b z ^ p ∂(levyMeasure α)
      ≤ ENNReal.ofReal (α * β ^ p * b ^ (p - α) / (p - α)) := by
  have hp0 : 0 < p := by linarith
  simp_rw [weight_rpow hβ ha hp0]
  rcases le_or_gt b a with hba | hab
  · rw [Ioc_eq_empty (not_lt.mpr hba)]
    simp
  have hb : 0 < b := ha.trans_lt hab
  rw [lintegral_indicator_rpow_levyMeasure hα _ p measurableSet_Ioc
    (fun z hz => ha.trans_lt hz.1)]
  have hint : IntervalIntegrable (fun z : ℝ => α * β ^ p * z ^ (p - 1 - α)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1 - α)).const_mul _
  calc ∫⁻ z in Ioc a b, ENNReal.ofReal (α * β ^ p * z ^ (p - 1 - α))
      ≤ ∫⁻ z in Ioc 0 b, ENNReal.ofReal (α * β ^ p * z ^ (p - 1 - α)) :=
        lintegral_mono_set (Ioc_subset_Ioc_left ha)
    _ = ENNReal.ofReal (∫ z in (0 : ℝ)..b, α * β ^ p * z ^ (p - 1 - α)) := by
        rw [intervalIntegral.integral_of_le hb.le, ofReal_integral_eq_lintegral_ofReal hint.1
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz =>
            mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hβ _)) (Real.rpow_nonneg hz.1.le _)))]
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
        congr 1
        rw [Real.zero_rpow (by linarith), show p - 1 - α + 1 = p - α by ring]
        ring

/-! ### The moment bound for `u_{(a,b]}` -/

/-- The rate `λ` in the moment bound of `u_{(a,b]}`.  It does not depend on `a`. -/
noncomputable def cutoffRate (d : ℕ) (α β b p : ℝ) : ℝ :=
  momentRate d (p - 1) (α * β ^ p * b ^ (p - α) / (p - α))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b : ℝ}

/-- **Moment bound for the cut-off solution with bounded jumps.**  For `α < p < 2` with
`d (p - 1) / 2 < 1`, `0 < a ≤ b` and `r ≥ 0`:
`E[u_{(a,b]}(r,x)^p] ≤ 2 exp(λ r)`, where `λ = cutoffRate d α β b p` does not depend on `a`. -/
theorem lintegral_cutoffSol_rpow_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) {p : ℝ} (hp : α < p) (hp2 : p < 2)
    (hpd : (d : ℝ) * (p - 1) / 2 < 1) {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∫⁻ ω, cutoffSol α β a b (N ω) (r, x) ^ p ∂P
      ≤ ENNReal.ofReal (2 * Real.exp (cutoffRate d α β b p * r)) := by
  have hα0 : 0 ≤ α := by linarith
  have hK : 0 ≤ α * β ^ p * b ^ (p - α) / (p - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg (ha.le.trans hab) _)) (by linarith)
  have hκ : ∫⁻ z, weight β a b z ^ (1 + (p - 1)) ∂(levyMeasure α)
      ≤ ENNReal.ofReal (α * β ^ p * b ^ (p - α) / (p - α)) := by
    rw [show 1 + (p - 1) = p by ring]
    exact lintegral_weight_rpow_le hα0 hβ ha.le hp
  have h := lintegral_sol_heat_rpow_le (ν' := levyMeasure α) hM (measurable_weight β a b)
    (mass_nonneg hα hβ ha hab) (lintegral_weight hα hβ ha hab) (θ := p - 1) (by linarith)
    (by linarith) hpd hK hκ (r, x) hr
  rw [show 1 + (p - 1) = p by ring] at h
  exact h

end StablePAM

#print axioms StablePAM.lintegral_sol_rpow_le
#print axioms StablePAM.lintegral_sol_heat_rpow_le
#print axioms StablePAM.lintegral_cutoffSol_rpow_le
