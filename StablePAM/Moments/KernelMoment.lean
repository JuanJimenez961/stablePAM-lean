/-
Moment bound for the point-to-point kernel with bounded jumps, for the heat kernel:

    E[𝒵(r₀, v₀; t, x)^p] ≤ P(Ω) · 2 exp(λ (t - r₀)) · ρ_{t-r₀}(x - v₀)^p,    p = 1 + θ,

when `∫ w^p dν' ≤ K₀`, `0 < θ < 1`, `dθ/2 < 1`, and `λ = momentRate d θ (4 K₀)`
(`lintegral_solK_heat_rpow_le`).  The measure `P` is arbitrary and the noise satisfies the Mecke
equation after time `r₀`; so the bound also holds after a change of measure by a density that
depends on the atoms before `r₀` only.

Proof: `lintegral_sol_add_rpow_le` of `Medium.lean` with the empty first configuration, and the
supersolution `b(t,x) = 2 e^{λ(t-r₀)} ρ_{t-r₀}(x - v₀)^p`.  The two inputs are
* `lintegral_heat_rpow_mul_heat_rpow_le`:
  `∫ ρ_a(x - v)^p ρ_b(v - y)^p dv ≤ σ^{-dθ/2} ρ_{a+b}(x - y)^p`, `σ = ab/(a+b)`;
* `lintegral_Ioo_bridge`: `∫_{r₀}^t 2 e^{λ(r-r₀)} σ(r)^{-ϑ} dr ≤ 8 e^{λ(t-r₀)} λ^{ϑ-1} Γ(1-ϑ)`.
-/
import StablePAM.Moments.Medium
import StablePAM.Moments.MomentBound

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### The empty first configuration, and supersolutions -/

section Abstract

variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞) {lam : Measure X}

lemma sol_zero (q : ℝ × X) : sol ρ w t₀ g 0 0 q = g q := by
  unfold sol
  rw [tsum_eq_single 0 (fun n hn => by
    cases n with
    | zero => exact absurd rfl hn
    | succ n => simp [chain])]
  simp [chain]

lemma solK_zero (a q : ℝ × X) : solK ρ w 0 0 a q = ρ (q.1 - a.1) q.2 a.2 := by
  unfold solK
  rw [sol_zero]
  rfl

/-- The Picard iterates are dominated by every supersolution. -/
lemma BK_le_of_supersolution (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X)) {b : ℝ × X → ℝ≥0∞}
    (hb : ∀ q : ℝ × X, t₀ ≤ q.1 → sol ρ w t₀ g cs m q ^ (1 + θ)
      + κ * ∫⁻ r in Ioo t₀ q.1, ∫⁻ v, solK ρ w cs m (r, v) q ^ (1 + θ) * b (r, v) ∂lam ≤ b q)
    (K : ℕ) (q : ℝ × X) (hq : t₀ ≤ q.1) : BK ρ w t₀ g lam cs θ κ m K q ≤ b q := by
  induction K generalizing q with
  | zero =>
    simp only [BK]
    exact zero_le
  | succ K ih =>
    rw [BK_succ]
    refine (add_le_add le_rfl (mul_le_mul' le_rfl ?_)).trans (hb q hq)
    exact setLIntegral_mono' measurableSet_Ioo fun r hr => lintegral_mono fun v =>
      mul_le_mul' le_rfl (ih (r, v) hr.1.le)

end Abstract

variable {d : ℕ}

/-! ### The product of two heat kernels -/

lemma heat1_neg (t u : ℝ) : heat1 t (-u) = heat1 t u := by
  unfold heat1
  rw [neg_sq]

lemma heat_comm (t : ℝ) (x y : Fin d → ℝ) : heat t x y = heat t y x := by
  unfold heat
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← heat1_neg t (y i - x i), neg_sub]

/-- `ρ_a(x - u) ρ_b(u - y) = ρ_{a+b}(x - y) ρ_σ(u - c)`, `σ = ab/(a+b)`, `c = (bx + ay)/(a+b)`. -/
lemma heat1_mul_heat1' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y u : ℝ) :
    heat1 a (x - u) * heat1 b (u - y)
      = heat1 (a + b) (x - y) * heat1 (a * b / (a + b)) (u - (b * x + a * y) / (a + b)) := by
  have hab : 0 < a + b := by positivity
  rw [heat1_mul_heat1 ha hb]
  congr 1
  unfold heat1
  have h1 : 2 * Real.pi * (a * b / (a + b)) = Real.pi / ((a + b) / (2 * a * b)) := by
    field_simp
  have h2 : -(u - (b * x + a * y) / (a + b)) ^ 2 / (2 * (a * b / (a + b)))
      = -((a + b) / (2 * a * b)) * (u - (b * x + a * y) / (a + b)) ^ 2 := by
    field_simp
  rw [h1, h2]

lemma heat_mul_heat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y v : Fin d → ℝ) :
    heat a x v * heat b v y
      = heat (a + b) x y * heat (a * b / (a + b)) v fun i => (b * x i + a * y i) / (a + b) := by
  have hn : ∀ (t : ℝ) (f : Fin d → ℝ), 0 ≤ ∏ i, heat1 t (f i) := fun t f =>
    Finset.prod_nonneg fun i _ => heat1_nonneg _ _
  have e : ∀ i, heat1 a (x i - v i) * heat1 b (v i - y i)
      = heat1 (a + b) (x i - y i)
        * heat1 (a * b / (a + b)) (v i - (b * x i + a * y i) / (a + b)) := fun i =>
    heat1_mul_heat1' ha hb (x i) (y i) (v i)
  unfold heat
  rw [← ENNReal.ofReal_mul (hn a fun i => x i - v i),
    ← ENNReal.ofReal_mul (hn (a + b) fun i => x i - y i),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [e]

/-- `∫ ρ_a(x - v)^p ρ_b(v - y)^p dv ≤ σ^{-dθ/2} ρ_{a+b}(x - y)^p`, `p = 1 + θ`, `σ = ab/(a+b)`. -/
lemma lintegral_heat_rpow_mul_heat_rpow_le {θ : ℝ} (h0 : 0 ≤ θ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (x y : Fin d → ℝ) :
    ∫⁻ v, heat a x v ^ (1 + θ) * heat b v y ^ (1 + θ)
      ≤ ENNReal.ofReal ((a * b / (a + b)) ^ (-((d : ℝ) * θ / 2))) * heat (a + b) x y ^ (1 + θ) := by
  have hσ : 0 < a * b / (a + b) := by positivity
  have hp : (0 : ℝ) ≤ 1 + θ := by linarith
  have hm : Measurable fun v : Fin d → ℝ =>
      heat (a * b / (a + b)) v fun i => (b * x i + a * y i) / (a + b) := by
    have h := measurable_heat.comp (by fun_prop : Measurable fun v : Fin d → ℝ =>
      (a * b / (a + b), v, fun i => (b * x i + a * y i) / (a + b)))
    exact h
  have hpt : ∀ v, heat a x v ^ (1 + θ) * heat b v y ^ (1 + θ)
      ≤ ENNReal.ofReal ((a * b / (a + b)) ^ (-((d : ℝ) * θ / 2))) * heat (a + b) x y ^ (1 + θ)
        * heat (a * b / (a + b)) v fun i => (b * x i + a * y i) / (a + b) := by
    intro v
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, heat_mul_heat ha hb, ENNReal.mul_rpow_of_nonneg _ _ hp,
      ← mul_rpow_self (heat (a * b / (a + b)) v _) h0]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (heat_rpow_le h0 hσ v _))).trans (le_of_eq ?_)
    ring
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hm]
  have h1 : ∫⁻ v, heat (a * b / (a + b)) v (fun i => (b * x i + a * y i) / (a + b)) = 1 := by
    have e : ∀ v : Fin d → ℝ,
        heat (a * b / (a + b)) v (fun i => (b * x i + a * y i) / (a + b))
          = heat (a * b / (a + b)) (fun i => (b * x i + a * y i) / (a + b)) v := fun v =>
      heat_comm _ _ _
    rw [lintegral_congr e]
    exact heat_lintegral_eq_one hσ _
  rw [h1, mul_one]

/-! ### The time integral -/

/-- `∫_0^∞ u^{-ϑ} e^{-λu} du = λ^{ϑ-1} Γ(1-ϑ)`, as a lower integral. -/
lemma lintegral_Ioi_rpow_mul_exp {ϑ lam : ℝ} (hϑ : ϑ < 1) (hlam : 0 < lam) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (1 - ϑ - 1) * Real.exp (-(lam * u)))
      = ENNReal.ofReal ((1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ)) := by
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - ϑ) (r := lam) (by linarith) hlam
  have hpos : 0 < (1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  have hI : IntegrableOn (fun s : ℝ => s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hint]; exact hpos.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)), hint]

lemma measurable_rpow_mul_exp (ϑ lam : ℝ) :
    Measurable fun s : ℝ => ENNReal.ofReal (s ^ (1 - ϑ - 1) * Real.exp (-(lam * s))) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul (by fun_prop : Measurable fun s : ℝ => Real.exp (-(lam * s))))

/-- `∫_{r₀}^t (t-r)^{-ϑ} e^{-λ(t-r)} dr ≤ λ^{ϑ-1} Γ(1-ϑ)`. -/
lemma lintegral_Ioo_rpow_mul_exp_sub_le {ϑ lam : ℝ} (hϑ : ϑ < 1) (hlam : 0 < lam) (r₀ t : ℝ) :
    ∫⁻ r in Ioo r₀ t, ENNReal.ofReal ((t - r) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - r))))
      ≤ ENNReal.ofReal ((1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ≥0∞, F = fun s => (Ioi (0 : ℝ)).indicator
      (fun s => ENNReal.ofReal (s ^ (1 - ϑ - 1) * Real.exp (-(lam * s)))) s := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact (measurable_rpow_mul_exp ϑ lam).indicator measurableSet_Ioi
  have e : ∀ r ∈ Ioo r₀ t,
      ENNReal.ofReal ((t - r) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - r)))) = F (t - r) := by
    intro r hr
    simp only [hF]
    rw [indicator_of_mem (show t - r ∈ Ioi (0 : ℝ) from sub_pos.mpr hr.2)]
  calc ∫⁻ r in Ioo r₀ t, ENNReal.ofReal ((t - r) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - r))))
      = ∫⁻ r in Ioo r₀ t, F (t - r) := setLIntegral_congr_fun measurableSet_Ioo e
    _ ≤ ∫⁻ r, F (t - r) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s, F s := (Measure.measurePreserving_sub_left volume t).lintegral_comp hFm
    _ = _ := by rw [hF, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_rpow_mul_exp hϑ hlam]

/-- `∫_{r₀}^t (r-r₀)^{-ϑ} e^{-λ(r-r₀)} dr ≤ λ^{ϑ-1} Γ(1-ϑ)`. -/
lemma lintegral_Ioo_rpow_mul_exp_sub_le' {ϑ lam : ℝ} (hϑ : ϑ < 1) (hlam : 0 < lam) (r₀ t : ℝ) :
    ∫⁻ r in Ioo r₀ t, ENNReal.ofReal ((r - r₀) ^ (1 - ϑ - 1) * Real.exp (-(lam * (r - r₀))))
      ≤ ENNReal.ofReal ((1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ≥0∞, F = fun s => (Ioo r₀ t).indicator
      (fun s => ENNReal.ofReal ((t - s) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - s))))) s :=
    ⟨_, rfl⟩
  have hm : Measurable fun s : ℝ =>
      ENNReal.ofReal ((t - s) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - s)))) :=
    (measurable_rpow_mul_exp ϑ lam).comp (measurable_const.sub measurable_id)
  have hFm : Measurable F := by
    rw [hF]
    exact hm.indicator measurableSet_Ioo
  have e : ∀ r, (Ioo r₀ t).indicator
      (fun r => ENNReal.ofReal ((r - r₀) ^ (1 - ϑ - 1) * Real.exp (-(lam * (r - r₀))))) r
      = F (r₀ + t - r) := by
    intro r
    simp only [hF]
    by_cases hr : r ∈ Ioo r₀ t
    · have hr' : r₀ + t - r ∈ Ioo r₀ t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [indicator_of_mem hr, indicator_of_mem hr', show t - (r₀ + t - r) = r - r₀ by ring]
    · have hr' : r₀ + t - r ∉ Ioo r₀ t := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hr, indicator_of_notMem hr']
  rw [← lintegral_indicator measurableSet_Ioo]
  simp_rw [e]
  rw [(Measure.measurePreserving_sub_left volume (r₀ + t)).lintegral_comp hFm, hF,
    lintegral_indicator measurableSet_Ioo]
  exact lintegral_Ioo_rpow_mul_exp_sub_le hϑ hlam r₀ t

lemma bridge_real {ϑ lam : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1) (hlam : 0 < lam) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    2 * Real.exp (lam * b) * (a * b / (a + b)) ^ (-ϑ)
      ≤ 4 * Real.exp (lam * (a + b)) * (a ^ (1 - ϑ - 1) * Real.exp (-(lam * a))
        + b ^ (1 - ϑ - 1) * Real.exp (-(lam * b))) := by
  have hab : 0 < a + b := by positivity
  have h2 : (2 : ℝ) ^ ϑ ≤ 2 := by
    calc (2 : ℝ) ^ ϑ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hϑ.le
      _ = 2 := Real.rpow_one 2
  have hhalf : ∀ c : ℝ, 0 < c → (c / 2) ^ (-ϑ) ≤ 2 * c ^ (-ϑ) := by
    intro c hc
    rw [Real.div_rpow hc.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hc.le _)
  have hE : 0 < Real.exp (lam * (a + b)) := Real.exp_pos _
  have hA : 0 ≤ a ^ (-ϑ) * Real.exp (-(lam * a)) :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le
  have hB : 0 ≤ b ^ (-ϑ) * Real.exp (-(lam * b)) :=
    mul_nonneg (Real.rpow_nonneg hb.le _) (Real.exp_pos _).le
  rw [show 1 - ϑ - 1 = -ϑ by ring]
  rcases le_total a b with hle | hle
  · have h1 : a / 2 ≤ a * b / (a + b) := by
      rw [div_le_div_iff₀ (by norm_num) hab]
      nlinarith
    have h3 : (a * b / (a + b)) ^ (-ϑ) ≤ 2 * a ^ (-ϑ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans (hhalf a ha)
    have he : Real.exp (lam * b) = Real.exp (lam * (a + b)) * Real.exp (-(lam * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * Real.exp (lam * b) * (a * b / (a + b)) ^ (-ϑ)
        ≤ 2 * Real.exp (lam * b) * (2 * a ^ (-ϑ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * Real.exp (lam * (a + b)) * (a ^ (-ϑ) * Real.exp (-(lam * a))) := by
          rw [he]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by positivity)
  · have h1 : b / 2 ≤ a * b / (a + b) := by
      rw [div_le_div_iff₀ (by norm_num) hab]
      nlinarith
    have h3 : (a * b / (a + b)) ^ (-ϑ) ≤ 2 * b ^ (-ϑ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans (hhalf b hb)
    have he : Real.exp (lam * (a + b)) * Real.exp (-(lam * b)) = Real.exp (lam * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp (lam * b) * b ^ (-ϑ)
        ≤ Real.exp (lam * (a + b)) * Real.exp (-(lam * b)) * b ^ (-ϑ) := by
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hlam.le)) (Real.rpow_nonneg hb.le _)
    calc 2 * Real.exp (lam * b) * (a * b / (a + b)) ^ (-ϑ)
        ≤ 2 * Real.exp (lam * b) * (2 * b ^ (-ϑ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * (Real.exp (lam * b) * b ^ (-ϑ)) := by ring
      _ ≤ 4 * (Real.exp (lam * (a + b)) * Real.exp (-(lam * b)) * b ^ (-ϑ)) :=
          mul_le_mul_of_nonneg_left he2 (by norm_num)
      _ = 4 * Real.exp (lam * (a + b)) * (b ^ (-ϑ) * Real.exp (-(lam * b))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity)

/-- `∫_{r₀}^t 2 e^{λ(r-r₀)} σ(r)^{-ϑ} dr ≤ 8 e^{λ(t-r₀)} λ^{ϑ-1} Γ(1-ϑ)`,
`σ(r) = (t-r)(r-r₀)/(t-r₀)`. -/
lemma lintegral_Ioo_bridge {ϑ lam : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1) (hlam : 0 < lam)
    (r₀ t : ℝ) :
    ∫⁻ r in Ioo r₀ t, ENNReal.ofReal (2 * Real.exp (lam * (r - r₀)))
        * ENNReal.ofReal (((t - r) * (r - r₀) / (t - r₀)) ^ (-ϑ))
      ≤ ENNReal.ofReal (2 * Real.exp (lam * (t - r₀))
          * (4 * ((1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ)))) := by
  have hR : 0 ≤ (1 / lam) ^ (1 - ϑ) * Real.Gamma (1 - ϑ) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)).le
  have hm1 : Measurable fun r : ℝ =>
      ENNReal.ofReal ((t - r) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - r)))) :=
    (measurable_rpow_mul_exp ϑ lam).comp (measurable_const.sub measurable_id)
  have hm2 : Measurable fun r : ℝ =>
      ENNReal.ofReal ((r - r₀) ^ (1 - ϑ - 1) * Real.exp (-(lam * (r - r₀)))) :=
    (measurable_rpow_mul_exp ϑ lam).comp (measurable_id.sub measurable_const)
  have hm12 : Measurable fun r : ℝ =>
      ENNReal.ofReal ((t - r) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - r))))
        + ENNReal.ofReal ((r - r₀) ^ (1 - ϑ - 1) * Real.exp (-(lam * (r - r₀)))) := hm1.add hm2
  have hpt : ∀ r ∈ Ioo r₀ t, ENNReal.ofReal (2 * Real.exp (lam * (r - r₀)))
        * ENNReal.ofReal (((t - r) * (r - r₀) / (t - r₀)) ^ (-ϑ))
      ≤ ENNReal.ofReal (4 * Real.exp (lam * (t - r₀)))
        * (ENNReal.ofReal ((t - r) ^ (1 - ϑ - 1) * Real.exp (-(lam * (t - r))))
          + ENNReal.ofReal ((r - r₀) ^ (1 - ϑ - 1) * Real.exp (-(lam * (r - r₀))))) := by
    intro r hr
    have ha : 0 < t - r := sub_pos.mpr hr.2
    have hb : 0 < r - r₀ := sub_pos.mpr hr.1
    have h := bridge_real (lam := lam) hϑ0 hϑ hlam ha hb
    rw [show t - r + (r - r₀) = t - r₀ by ring] at h
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le)
        (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
  refine (mul_le_mul' le_rfl (add_le_add (lintegral_Ioo_rpow_mul_exp_sub_le hϑ hlam r₀ t)
    (lintegral_Ioo_rpow_mul_exp_sub_le' hϑ hlam r₀ t))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hR hR, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### The moment bound for the kernel -/

variable {P : Measure Ω} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {ν' : Measure ℝ}
  [SFinite ν']

/-- **Moment bound for the point-to-point kernel.**  Let `N` satisfy the Mecke equation after
time `r₀` under `P`, with intensity `dr dy ν'(dz)`, `∫ w dν' = c`, `∫ w^{1+θ} dν' ≤ K₀`,
`0 < θ < 1` and `dθ/2 < 1`.  Then, for `t ≥ r₀`,
`E[𝒵(r₀, v₀; t, x)^{1+θ}] ≤ P(Ω) 2 exp(λ (t - r₀)) ρ_{t-r₀}(x - v₀)^{1+θ}`,
`λ = momentRate d θ (4 K₀)`. -/
theorem lintegral_solK_heat_rpow_le {r₀ : ℝ}
    (hM : MeckeAfter r₀ N P
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod ν')))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {c : ℝ} (hc : 0 ≤ c)
    (hC : ∫⁻ z, w z ∂ν' = ENNReal.ofReal c) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hd : (d : ℝ) * θ / 2 < 1) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hκ : ∫⁻ z, w z ^ (1 + θ) ∂ν' ≤ ENNReal.ofReal K₀) (v₀ : Fin d → ℝ)
    (q : ℝ × (Fin d → ℝ)) (hq : r₀ ≤ q.1) :
    ∫⁻ ω, solK heat w c (N ω) (r₀, v₀) q ^ (1 + θ) ∂P
      ≤ P univ * (ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀)))
          * heat (q.1 - r₀) q.2 v₀ ^ (1 + θ)) := by
  have hK4 : 0 ≤ 4 * K₀ := by positivity
  have hlam : 0 < momentRate d θ (4 * K₀) := momentRate_pos hK4 hd
  have hϑ0 : 0 ≤ (d : ℝ) * θ / 2 := by positivity
  have hmain := lintegral_sol_add_rpow_le heat w r₀ (kprof heat r₀ v₀) hM
    isTransitionDensity_heat hw (isHarmonic_kprof heat isTransitionDensity_heat r₀ v₀) 0 hc hC
    h0 h1 (0 : Measure (Atom (Fin d → ℝ))) q hq
  simp only [zero_add] at hmain
  refine hmain.trans (mul_le_mul' le_rfl (iSup_le fun K => ?_))
  refine BK_le_of_supersolution heat w r₀ (kprof heat r₀ v₀) 0 θ _ 0
    (b := fun q => ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀)))
      * heat (q.1 - r₀) q.2 v₀ ^ (1 + θ)) ?_ K q hq
  intro q hq
  simp only [sol_zero, solK_zero]
  show heat (q.1 - r₀) q.2 v₀ ^ (1 + θ) + _ ≤ _
  have hin : ∀ r ∈ Ioo r₀ q.1, ∫⁻ v, heat (q.1 - r) q.2 v ^ (1 + θ)
        * (ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀)))
          * heat (r - r₀) v v₀ ^ (1 + θ))
      ≤ ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀)))
        * ENNReal.ofReal (((q.1 - r) * (r - r₀) / (q.1 - r₀)) ^ (-((d : ℝ) * θ / 2)))
        * heat (q.1 - r₀) q.2 v₀ ^ (1 + θ) := by
    intro r hr
    have ha : 0 < q.1 - r := sub_pos.mpr hr.2
    have hb : 0 < r - r₀ := sub_pos.mpr hr.1
    have hm : Measurable fun v : Fin d → ℝ =>
        heat (q.1 - r) q.2 v ^ (1 + θ) * heat (r - r₀) v v₀ ^ (1 + θ) := by
      have h1' := measurable_heat.comp
        (by fun_prop : Measurable fun v : Fin d → ℝ => (q.1 - r, q.2, v))
      have h2' := measurable_heat.comp
        (by fun_prop : Measurable fun v : Fin d → ℝ => (r - r₀, v, v₀))
      exact (h1'.pow_const _).mul (h2'.pow_const _)
    have e : ∀ v, heat (q.1 - r) q.2 v ^ (1 + θ)
          * (ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀)))
            * heat (r - r₀) v v₀ ^ (1 + θ))
        = ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀)))
          * (heat (q.1 - r) q.2 v ^ (1 + θ) * heat (r - r₀) v v₀ ^ (1 + θ)) := fun v => by ring
    simp_rw [e]
    rw [lintegral_const_mul _ hm, mul_assoc]
    have hb' := lintegral_heat_rpow_mul_heat_rpow_le h0.le ha hb q.2 v₀
    rw [show q.1 - r + (r - r₀) = q.1 - r₀ by ring] at hb'
    exact mul_le_mul' le_rfl hb'
  have hmr : Measurable fun r : ℝ =>
      ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀)))
        * ENNReal.ofReal (((q.1 - r) * (r - r₀) / (q.1 - r₀)) ^ (-((d : ℝ) * θ / 2))) := by
    have h1' : Measurable fun r : ℝ =>
        ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀))) := by fun_prop
    have h2' : Measurable fun r : ℝ => ((q.1 - r) * (r - r₀) / (q.1 - r₀)) := by fun_prop
    exact h1'.mul (ENNReal.measurable_ofReal.comp (h2'.pow_const _))
  have hΓ : 0 < Real.Gamma (1 - (d : ℝ) * θ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hR : 0 ≤ (1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
      * Real.Gamma (1 - (d : ℝ) * θ / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hΓ.le
  have hE : 1 ≤ Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀)) :=
    Real.one_le_exp (mul_nonneg hlam.le (sub_nonneg.mpr hq))
  have hs := momentRate_spec (d := d) hK4 hd
  have hX : 0 ≤ 2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀))
      * (4 * ((1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
        * Real.Gamma (1 - (d : ℝ) * θ / 2))) := by positivity
  have hint : ∫⁻ r in Ioo r₀ q.1, ∫⁻ v, heat (q.1 - r) q.2 v ^ (1 + θ)
        * (ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (r - r₀)))
          * heat (r - r₀) v v₀ ^ (1 + θ))
      ≤ ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀))
          * (4 * ((1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
            * Real.Gamma (1 - (d : ℝ) * θ / 2))))
        * heat (q.1 - r₀) q.2 v₀ ^ (1 + θ) := by
    refine (setLIntegral_mono' measurableSet_Ioo hin).trans ?_
    rw [lintegral_mul_const _ hmr]
    exact mul_le_mul' (lintegral_Ioo_bridge hϑ0 hd hlam r₀ q.1) le_rfl
  refine (add_le_add le_rfl (mul_le_mul' hκ hint)).trans ?_
  have e2 : heat (q.1 - r₀) q.2 v₀ ^ (1 + θ) + ENNReal.ofReal K₀
        * (ENNReal.ofReal (2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀))
            * (4 * ((1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
              * Real.Gamma (1 - (d : ℝ) * θ / 2))))
          * heat (q.1 - r₀) q.2 v₀ ^ (1 + θ))
      = ENNReal.ofReal (1 + K₀ * (2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀))
            * (4 * ((1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
              * Real.Gamma (1 - (d : ℝ) * θ / 2)))))
        * heat (q.1 - r₀) q.2 v₀ ^ (1 + θ) := by
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hK₀ hX), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hK₀]
    ring
  rw [e2]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h3 : K₀ * (2 * Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀))
        * (4 * ((1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
          * Real.Gamma (1 - (d : ℝ) * θ / 2))))
      = Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀)) * (2 * (4 * K₀)
        * ((1 / momentRate d θ (4 * K₀)) ^ (1 - (d : ℝ) * θ / 2)
          * Real.Gamma (1 - (d : ℝ) * θ / 2))) := by ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left hs
    (by linarith : (0 : ℝ) ≤ Real.exp (momentRate d θ (4 * K₀) * (q.1 - r₀)))]

end StablePAM

#print axioms StablePAM.lintegral_sol_add_rpow_le
#print axioms StablePAM.lintegral_solK_heat_rpow_le
