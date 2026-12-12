/-
The moment bound (2.19) of the manuscript, along a sequence of cut-off levels:
for `1 < e < α < p < 2` with `d (p - 1) / 2 < 1` and cut-off levels `a 0 ≥ a 1 ≥ … > 0`,

    sup_k E[u_{(a_k,∞)}(t,x)^e] ≤ 4 exp(Λ t),

where `Λ` does not depend on `k` (`lintegral_levelSol_rpow_le`).

Proof.  The atoms with marks `> a 0` (large) are averaged first, with the atoms with marks in
`(a k, a 0]` (small) fixed: by `lintegral_sol_add_rpow_le` (`Medium.lean`) the conditional
moment of order `e` is at most `sup_K BK K`, where `BK` is built from the solution `u_m` and the
kernel `Z_m` of the small atoms alone.  Then the small atoms are averaged
(`lintegral_BK_heat_le`): the moments of order `p` of `u_m` and of `Z_m` are bounded
(`MomentBound.lean`, `KernelMoment.lean`), the factor `BK K (r,v)` depends on the atoms before
time `r` only, and Hölder's inequality passes from the order `p` to the order `e`.
-/
import StablePAM.Moments.KernelMoment
import StablePAM.Solution.Existence

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Auxiliary inequalities -/

/-- `∫ f^s ≤ (∫ f^t)^{s/t} μ(Ω)^{1 - s/t}` for `0 < s < t`. -/
lemma lintegral_rpow_le_rpow_lintegral_mul {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∫⁻ ω, f ω ^ s ∂μ ≤ (∫⁻ ω, f ω ^ t ∂μ) ^ (s / t) * μ univ ^ (1 - s / t) := by
  have ht : 0 < t := hs.trans hst
  have h := lintegral_mul_rpow_le (μ := μ) (G := fun _ => 1) (H := fun ω => f ω ^ t)
    measurable_const (hf.pow_const t) (div_pos hs ht) ((div_lt_one ht).mpr hst)
  simp only [one_mul, lintegral_one] at h
  have e : ∀ ω, (f ω ^ t) ^ (s / t) = f ω ^ s := fun ω => by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp_rw [e] at h
  exact h

lemma ofReal_rpow_le_self {x γ : ℝ} (hx : 1 ≤ x) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ENNReal.ofReal x ^ γ ≤ ENNReal.ofReal x := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) hγ0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc x ^ γ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hγ1
    _ = x := Real.rpow_one x

/-- `∫ ρ_t(x - v)^{1+θ} dv ≤ t^{-dθ/2}`. -/
lemma lintegral_heat_rpow_le {θ : ℝ} (h0 : 0 ≤ θ) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    ∫⁻ v, heat t x v ^ (1 + θ) ≤ ENNReal.ofReal (t ^ (-((d : ℝ) * θ / 2))) := by
  have hm : Measurable fun v : Fin d → ℝ => heat t x v := by
    have h := measurable_heat.comp (by fun_prop : Measurable fun v : Fin d → ℝ => (t, x, v))
    exact h
  have hpt : ∀ v, heat t x v ^ (1 + θ)
      ≤ ENNReal.ofReal (t ^ (-((d : ℝ) * θ / 2))) * heat t x v := by
    intro v
    rw [← mul_rpow_self _ h0, mul_comm]
    exact mul_le_mul' (heat_rpow_le h0 ht x v) le_rfl
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hm, heat_lintegral_eq_one ht x, mul_one]

/-! ### The average over the small atoms -/

section Small

variable {P : Measure Ω} [IsProbabilityMeasure P] {Ns : Kernel Ω (Atom (Fin d → ℝ))}
  [IsSFiniteKernel Ns] {νs : Measure ℝ} [SFinite νs]

omit [IsProbabilityMeasure P] in
/-- The moment of order `1 + θ₂` of the kernel, against a weight `H` that depends on the atoms
before time `r` only. -/
lemma lintegral_solK_rpow_mul_weight_le
    (hM : SatisfiesMecke Ns P
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod νs)))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {cs : ℝ} (hcs : 0 ≤ cs)
    (hC : ∫⁻ z, w z ∂νs = ENNReal.ofReal cs) {θ₁ θ₂ : ℝ} (h20 : 0 < θ₂) (h21 : θ₂ < θ₁)
    (h11 : θ₁ < 1) (hd : (d : ℝ) * θ₁ / 2 < 1) {Ks : ℝ} (hKs : 0 ≤ Ks)
    (hκs : ∫⁻ z, w z ^ (1 + θ₁) ∂νs ≤ ENNReal.ofReal Ks)
    (H : Measure (Atom (Fin d → ℝ)) → ℝ≥0∞) (hH : Measurable fun ω => H (Ns ω)) {r : ℝ}
    (hinv : ∀ ω p, r < p.1 → H (Ns ω + Measure.dirac p) = H (Ns ω)) (v : Fin d → ℝ)
    (q : ℝ × (Fin d → ℝ)) (hq : r ≤ q.1) :
    ∫⁻ ω, solK heat w cs (Ns ω) (r, v) q ^ (1 + θ₂) * H (Ns ω) ∂P
      ≤ (∫⁻ ω, H (Ns ω) ∂P)
        * (ENNReal.ofReal (2 * Real.exp (momentRate d θ₁ (4 * Ks) * (q.1 - r)))
          * heat (q.1 - r) q.2 v ^ (1 + θ₂)) := by
  have h10 : 0 < θ₁ := h20.trans h21
  have hγ0 : 0 < (1 + θ₂) / (1 + θ₁) := by positivity
  have hγ1 : (1 + θ₂) / (1 + θ₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hMw := (meckeAfter_of_satisfiesMecke hM r).withDensity H hH hinv
  have hZ : Measurable fun ω : Ω => solK heat w cs (Ns ω) (r, v) q := by
    have h := (measurable_solK_kernel heat w measurable_heat hw cs Ns).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (((r, v), q), ω))
    exact h
  have hk := lintegral_solK_heat_rpow_le hMw hw hcs hC h10 h11 hd hKs hκs v q hq
  have hly := lintegral_rpow_le_rpow_lintegral_mul (μ := P.withDensity fun ω => H (Ns ω)) hZ
    (s := 1 + θ₂) (t := 1 + θ₁) (by linarith) (by linarith)
  have hE : (1 : ℝ) ≤ 2 * Real.exp (momentRate d θ₁ (4 * Ks) * (q.1 - r)) := by
    have := Real.one_le_exp (mul_nonneg (momentRate_pos (d := d) (θ := θ₁)
      (by positivity : (0 : ℝ) ≤ 4 * Ks) hd).le (sub_nonneg.mpr hq))
    linarith
  have e1 : ∫⁻ ω, solK heat w cs (Ns ω) (r, v) q ^ (1 + θ₂) * H (Ns ω) ∂P
      = ∫⁻ ω, solK heat w cs (Ns ω) (r, v) q ^ (1 + θ₂) ∂(P.withDensity fun ω => H (Ns ω)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hH (hZ.pow_const _)]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm]
  rw [e1, ← withDensity_univ (P := P) fun ω => H (Ns ω)]
  refine (hly.trans (mul_le_mul' (ENNReal.rpow_le_rpow hk hγ0.le) le_rfl)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, mul_right_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ hγ0.le (by linarith),
    show (1 + θ₂) / (1 + θ₁) + (1 - (1 + θ₂) / (1 + θ₁)) = 1 by ring, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, ← ENNReal.rpow_mul,
    show (1 + θ₁) * ((1 + θ₂) / (1 + θ₁)) = 1 + θ₂ by field_simp]
  exact mul_le_mul' le_rfl (mul_le_mul' (ofReal_rpow_le_self hE hγ0.le hγ1.le) le_rfl)

/-- The rate in the bound (2.19). -/
noncomputable def rate218 (d : ℕ) (θ₁ θ₂ Ks Kl : ℝ) : ℝ :=
  momentRate d θ₁ Ks + momentRate d θ₁ (4 * Ks) + momentRate d θ₂ (2 * Kl)

/-- **The average of the Picard iterates `BK` over the small atoms.**  If the small atoms have
`∫ w^{1+θ₁} dνs ≤ Ks` and `κ ≤ Kl`, then for `0 < θ₂ < θ₁ < 1`, `d θ₁ / 2 < 1`,
`E[BK K (q)] ≤ 4 exp(Λ q.1)` for every `K`. -/
theorem lintegral_BK_heat_le
    (hM : SatisfiesMecke Ns P
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod νs)))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {cs : ℝ} (hcs : 0 ≤ cs)
    (hC : ∫⁻ z, w z ∂νs = ENNReal.ofReal cs) {θ₁ θ₂ : ℝ} (h20 : 0 < θ₂) (h21 : θ₂ < θ₁)
    (h11 : θ₁ < 1) (hd : (d : ℝ) * θ₁ / 2 < 1) {Ks : ℝ} (hKs : 0 ≤ Ks)
    (hκs : ∫⁻ z, w z ^ (1 + θ₁) ∂νs ≤ ENNReal.ofReal Ks) {κ : ℝ≥0∞} {Kl : ℝ} (hKl : 0 ≤ Kl)
    (hκ : κ ≤ ENNReal.ofReal Kl) (K : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, BK heat w 0 (fun _ => 1) volume cs θ₂ κ (Ns ω) K q ∂P
      ≤ ENNReal.ofReal (4 * Real.exp (rate218 d θ₁ θ₂ Ks Kl * q.1)) := by
  have h10 : 0 < θ₁ := h20.trans h21
  have hd2 : (d : ℝ) * θ₂ / 2 < 1 := by
    have : (d : ℝ) * θ₂ ≤ (d : ℝ) * θ₁ := mul_le_mul_of_nonneg_left h21.le (Nat.cast_nonneg d)
    linarith
  obtain ⟨l1, hl1⟩ : ∃ l, l = momentRate d θ₁ Ks := ⟨_, rfl⟩
  obtain ⟨lK, hlK⟩ : ∃ l, l = momentRate d θ₁ (4 * Ks) := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ l, l = momentRate d θ₂ (2 * Kl) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (1 / mu) ^ (1 - (d : ℝ) * θ₂ / 2)
      * Real.Gamma (1 - (d : ℝ) * θ₂ / 2) := ⟨_, rfl⟩
  have hl1p : 0 < l1 := by rw [hl1]; exact momentRate_pos hKs hd
  have hlKp : 0 < lK := by rw [hlK]; exact momentRate_pos (by positivity) hd
  have hmup : 0 < mu := by rw [hmu]; exact momentRate_pos (by positivity) hd2
  have hΛ : rate218 d θ₁ θ₂ Ks Kl = l1 + lK + mu := by rw [hl1, hlK, hmu, rate218]
  have hspec : 2 * (2 * Kl) * R ≤ 1 := by
    rw [hRdef, hmu]
    exact momentRate_spec (by positivity) hd2
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_pos_of_pos (by linarith)).le
  rw [hΛ]
  induction K generalizing q with
  | zero =>
    simp only [BK, lintegral_zero]
    exact zero_le
  | succ K ih =>
    obtain ⟨G, hGdef⟩ : ∃ G : (ℝ × (Fin d → ℝ)) × Ω → ℝ≥0∞, G = fun z =>
        solK heat w cs (Ns z.2) z.1 q ^ (1 + θ₂)
          * BK heat w 0 (fun _ => 1) volume cs θ₂ κ (Ns z.2) K z.1 := ⟨_, rfl⟩
    have hBK := measurable_BK_kernel heat w 0 (fun _ => (1 : ℝ≥0∞))
      (lam := (volume : Measure (Fin d → ℝ))) measurable_heat hw measurable_const cs θ₂ κ Ns K
    have hG : Measurable G := by
      have h1 := (measurable_solK_kernel heat w measurable_heat hw cs Ns).comp
        (by fun_prop : Measurable fun z : (ℝ × (Fin d → ℝ)) × Ω => ((z.1, q), z.2))
      rw [hGdef]
      exact (h1.pow_const _).mul hBK
    have hU0 : Measurable fun ω : Ω => sol heat w 0 (fun _ => 1) cs (Ns ω) q := by
      have h := (measurable_sol_kernel heat w 0 (fun _ => (1 : ℝ≥0∞)) measurable_heat hw
        measurable_const cs Ns).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
      exact h
    have hI : Measurable fun ω : Ω => ∫⁻ r in Ioo 0 q.1, ∫⁻ v, G ((r, v), ω) := by
      have h := measurable_lintegral_Ioo_lintegral (lam := (volume : Measure (Fin d → ℝ))) 0
        (T := fun _ : Ω => q.1) measurable_const (F := G) hG
      exact h
    have e0 : ∀ ω, BK heat w 0 (fun _ => 1) volume cs θ₂ κ (Ns ω) (K + 1) q
        = sol heat w 0 (fun _ => 1) cs (Ns ω) q ^ (1 + θ₂)
          + κ * ∫⁻ r in Ioo 0 q.1, ∫⁻ v, G ((r, v), ω) := by
      intro ω
      rw [BK_succ, hGdef]
    rw [lintegral_congr e0, lintegral_add_left (hU0.pow_const _), lintegral_const_mul _ hI]
    -- the first term
    have hT1 : ∫⁻ ω, sol heat w 0 (fun _ => 1) cs (Ns ω) q ^ (1 + θ₂) ∂P
        ≤ ENNReal.ofReal (2 * Real.exp (l1 * q.1)) := by
      have hs := lintegral_sol_heat_rpow_le hM hw hcs hC h10 h11 hd hKs hκs q hq
      rw [← hl1] at hs
      have hly := lintegral_rpow_le_rpow_lintegral_mul (μ := P) hU0 (s := 1 + θ₂)
        (t := 1 + θ₁) (by linarith) (by linarith)
      rw [measure_univ, ENNReal.one_rpow, mul_one] at hly
      have hγ0 : 0 < (1 + θ₂) / (1 + θ₁) := by positivity
      have hγ1 : (1 + θ₂) / (1 + θ₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hE : (1 : ℝ) ≤ 2 * Real.exp (l1 * q.1) := by
        have := Real.one_le_exp (mul_nonneg hl1p.le hq)
        linarith
      exact hly.trans ((ENNReal.rpow_le_rpow hs hγ0.le).trans
        (ofReal_rpow_le_self hE hγ0.le hγ1.le))
    -- the second term
    have hT2 : κ * ∫⁻ ω, (∫⁻ r in Ioo 0 q.1, ∫⁻ v, G ((r, v), ω)) ∂P
        ≤ ENNReal.ofReal (2 * Real.exp ((l1 + lK + mu) * q.1)) := by
      have hsw : ∫⁻ ω, (∫⁻ r in Ioo 0 q.1, ∫⁻ v, G ((r, v), ω)) ∂P
          = ∫⁻ r in Ioo 0 q.1, ∫⁻ v, ∫⁻ ω, G ((r, v), ω) ∂P := by
        have h1 : ∀ ω, ∫⁻ r in Ioo 0 q.1, ∫⁻ v, G ((r, v), ω)
            = ∫⁻ z, G (z, ω) ∂(((volume : Measure ℝ).restrict (Ioo 0 q.1)).prod
                (volume : Measure (Fin d → ℝ))) := fun ω => by
          have hm : Measurable fun z : ℝ × (Fin d → ℝ) => G (z, ω) :=
            hG.comp (measurable_id.prodMk measurable_const)
          exact (lintegral_prod _ hm.aemeasurable).symm
        have h2 : ∫⁻ ω, ∫⁻ z, G (z, ω) ∂(((volume : Measure ℝ).restrict (Ioo 0 q.1)).prod
                (volume : Measure (Fin d → ℝ))) ∂P
            = ∫⁻ z, ∫⁻ ω, G (z, ω) ∂P ∂(((volume : Measure ℝ).restrict (Ioo 0 q.1)).prod
                (volume : Measure (Fin d → ℝ))) :=
          lintegral_lintegral_swap (f := fun ω z => G (z, ω))
            (hG.comp measurable_swap).aemeasurable
        have hm2 : Measurable fun z : ℝ × (Fin d → ℝ) => ∫⁻ ω, G (z, ω) ∂P :=
          hG.lintegral_prod_right'
        rw [lintegral_congr h1, h2]
        exact lintegral_prod _ hm2.aemeasurable
      have hpt : ∀ r ∈ Ioo (0 : ℝ) q.1, ∫⁻ v, ∫⁻ ω, G ((r, v), ω) ∂P
          ≤ ENNReal.ofReal (4 * Real.exp ((l1 + lK) * q.1))
            * (ENNReal.ofReal ((q.1 - r) ^ (-((d : ℝ) * θ₂ / 2)))
              * ENNReal.ofReal (2 * Real.exp (mu * r))) := by
        intro r hr
        have hv : ∀ v, ∫⁻ ω, G ((r, v), ω) ∂P
            ≤ ENNReal.ofReal (4 * Real.exp ((l1 + lK + mu) * r))
              * (ENNReal.ofReal (2 * Real.exp (lK * (q.1 - r)))
                * heat (q.1 - r) q.2 v ^ (1 + θ₂)) := by
          intro v
          have hH : Measurable fun ω : Ω =>
              BK heat w 0 (fun _ => 1) volume cs θ₂ κ (Ns ω) K (r, v) := by
            have h := hBK.comp
              (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((r, v), ω))
            exact h
          have hk := lintegral_solK_rpow_mul_weight_le hM hw hcs hC h20 h21 h11 hd hKs hκs
            (fun m => BK heat w 0 (fun _ => 1) volume cs θ₂ κ m K (r, v)) hH
            (fun ω p hp => BK_add_dirac heat w 0 (fun _ => 1) cs θ₂ κ (Ns ω) p K (r, v) hp.le)
            v q hr.2.le
          rw [← hlK] at hk
          rw [hGdef]
          exact hk.trans (mul_le_mul' (ih (r, v) hr.1.le) le_rfl)
        refine (lintegral_mono hv).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (lintegral_heat_rpow_le h20.le (sub_pos.mpr hr.2) q.2))).trans ?_
        have hD : 0 ≤ (q.1 - r) ^ (-((d : ℝ) * θ₂ / 2)) :=
          Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _
        have hexp : Real.exp ((l1 + lK + mu) * r) * Real.exp (lK * (q.1 - r))
            ≤ Real.exp ((l1 + lK) * q.1) * Real.exp (mu * r) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_le_mul_of_nonneg_left hr.2.le hl1p.le]
        have ha1 : (0 : ℝ) ≤ 4 * Real.exp ((l1 + lK + mu) * r) := by positivity
        have ha2 : (0 : ℝ) ≤ 2 * Real.exp (lK * (q.1 - r)) := by positivity
        have ha3 : (0 : ℝ) ≤ 4 * Real.exp ((l1 + lK) * q.1) := by positivity
        calc ENNReal.ofReal (4 * Real.exp ((l1 + lK + mu) * r))
              * (ENNReal.ofReal (2 * Real.exp (lK * (q.1 - r)))
                * ENNReal.ofReal ((q.1 - r) ^ (-((d : ℝ) * θ₂ / 2))))
            = ENNReal.ofReal (4 * Real.exp ((l1 + lK + mu) * r)
                * (2 * Real.exp (lK * (q.1 - r)) * (q.1 - r) ^ (-((d : ℝ) * θ₂ / 2)))) := by
              rw [ENNReal.ofReal_mul ha1, ENNReal.ofReal_mul ha2]
          _ ≤ ENNReal.ofReal (4 * Real.exp ((l1 + lK) * q.1)
                * ((q.1 - r) ^ (-((d : ℝ) * θ₂ / 2)) * (2 * Real.exp (mu * r)))) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hexp hD])
          _ = _ := by rw [ENNReal.ofReal_mul ha3, ENNReal.ofReal_mul hD]
      have hRint := lintegral_Ioo_rpow_mul_exp_le (ϑ := (d : ℝ) * θ₂ / 2) hd2 hmup q.1
      rw [← hRdef] at hRint
      have hb1 : (0 : ℝ) ≤ 4 * Real.exp ((l1 + lK) * q.1) := by positivity
      have hEE : Real.exp ((l1 + lK) * q.1) * Real.exp (mu * q.1)
          = Real.exp ((l1 + lK + mu) * q.1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsw]
      calc κ * ∫⁻ r in Ioo 0 q.1, ∫⁻ v, ∫⁻ ω, G ((r, v), ω) ∂P
          ≤ ENNReal.ofReal Kl * ∫⁻ r in Ioo 0 q.1,
              ENNReal.ofReal (4 * Real.exp ((l1 + lK) * q.1))
                * (ENNReal.ofReal ((q.1 - r) ^ (-((d : ℝ) * θ₂ / 2)))
                  * ENNReal.ofReal (2 * Real.exp (mu * r))) :=
            mul_le_mul' hκ (setLIntegral_mono' measurableSet_Ioo hpt)
        _ ≤ ENNReal.ofReal Kl * (ENNReal.ofReal (4 * Real.exp ((l1 + lK) * q.1))
              * ENNReal.ofReal (2 * Real.exp (mu * q.1) * R)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hRint)
        _ = ENNReal.ofReal (Kl * (4 * Real.exp ((l1 + lK) * q.1)
              * (2 * Real.exp (mu * q.1) * R))) := by
            rw [ENNReal.ofReal_mul hKl, ENNReal.ofReal_mul hb1]
        _ ≤ ENNReal.ofReal (2 * Real.exp ((l1 + lK + mu) * q.1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc Kl * (4 * Real.exp ((l1 + lK) * q.1) * (2 * Real.exp (mu * q.1) * R))
                = 2 * (2 * Kl) * R
                  * (2 * (Real.exp ((l1 + lK) * q.1) * Real.exp (mu * q.1))) := by ring
              _ ≤ 1 * (2 * (Real.exp ((l1 + lK) * q.1) * Real.exp (mu * q.1))) :=
                  mul_le_mul_of_nonneg_right hspec (by positivity)
              _ = 2 * Real.exp ((l1 + lK + mu) * q.1) := by rw [hEE, one_mul]
    refine (add_le_add hT1 hT2).trans ?_
    have hle : Real.exp (l1 * q.1) ≤ Real.exp ((l1 + lK + mu) * q.1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ENNReal.ofReal (2 * Real.exp (l1 * q.1))
          + ENNReal.ofReal (2 * Real.exp ((l1 + lK + mu) * q.1))
        = ENNReal.ofReal (2 * Real.exp (l1 * q.1) + 2 * Real.exp ((l1 + lK + mu) * q.1)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (4 * Real.exp ((l1 + lK + mu) * q.1)) :=
          ENNReal.ofReal_le_ofReal (by linarith)

end Small

/-! ### The atoms with marks in `(a k, a 0]` -/

variable {α β : ℝ} {a : ℕ → ℝ}

/-- The Lévy measure restricted to the marks in `(a k, a 0]`. -/
noncomputable def smallMark (α : ℝ) (a : ℕ → ℝ) (k : ℕ) : Measure ℝ :=
  (levyMeasure α).restrict (Ioc (a k) (a 0))

instance (α : ℝ) (a : ℕ → ℝ) (k : ℕ) : SFinite (smallMark α a k) := by
  unfold smallMark
  infer_instance

/-- The atoms with marks in the bands `1, …, k`, as a kernel on the sample space. -/
noncomputable def smallKernel (d : ℕ) (k : ℕ) : Kernel (BandSpace d) (Atom (Fin d → ℝ)) :=
  superKernel fun n => if 1 ≤ n ∧ n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0

lemma isSFiniteKernel_ite' (k n : ℕ) :
    IsSFiniteKernel (if 1 ≤ n ∧ n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0) := by
  split_ifs <;> infer_instance

instance (d : ℕ) (k : ℕ) : IsSFiniteKernel (smallKernel d k) := by
  unfold smallKernel
  have := fun n => isSFiniteKernel_ite' (d := d) k n
  infer_instance

/-- Resampling the band `0`: the atoms with marks `> a k` are the atoms with marks in
`(a k, a 0]` plus the new atoms with marks `> a 0`. -/
lemma levelNoise_update_zero (k : ℕ) (ω : BandSpace d) (b : SeqConfig (Atom (Fin d → ℝ))) :
    levelNoise k (update ω 0 b) = smallKernel d k ω + seqConfigKernel (Atom (Fin d → ℝ)) b := by
  have e := superKernel_update
    (fun n => if n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0) 0 ω b
  simp only [Nat.zero_le, ↓reduceIte] at e
  have h2 : superRest (fun n => if n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0) 0 ω
      = smallKernel d k ω := by
    rw [smallKernel, superKernel_apply, superRest]
    congr 1
    funext j
    by_cases hj : j = 0
    · simp [hj]
    · have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      simp [hj, h1]
  rw [← levelKernel_apply, levelKernel, e, h2, add_comm]

lemma antitone_le_zero (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) : a k ≤ a 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (hanti k).trans ih

lemma sum_smallIntensity (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) :
    Measure.sum (fun n => if 1 ≤ n ∧ n ≤ k then bandIntensity d α a n else 0)
      = (volume : Measure ℝ).prod
        ((volume : Measure (Fin d → ℝ)).prod (smallMark α a k)) := by
  have hA : Measure.sum (fun n => if 1 ≤ n ∧ n ≤ k then bandIntensity d α a n else 0)
      = ∑ n ∈ Finset.range (k + 1), if 1 ≤ n then bandIntensity d α a n else 0 := by
    ext s hs
    rw [Measure.sum_apply _ hs,
      tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn => by
        have h : ¬ (1 ≤ n ∧ n ≤ k) := by
          rw [Finset.mem_range] at hn
          omega
        simp [h])]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp [h]
  rw [hA]
  clear hA
  induction k with
  | zero => simp [smallMark]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_left (by omega : 1 ≤ k + 1)]
    unfold bandIntensity smallMark band
    have hdisj : Disjoint (Ioc (a k) (a 0)) (Ioc (a (k + 1)) (a k)) :=
      Set.disjoint_left.mpr fun z hz hz' => (not_lt.mpr hz'.2) hz.1
    have hun : Ioc (a k) (a 0) ∪ Ioc (a (k + 1)) (a k) = Ioc (a (k + 1)) (a 0) := by
      rw [union_comm, Ioc_union_Ioc_eq_Ioc (hanti k) (antitone_le_zero hanti k)]
    rw [← Measure.prod_add, ← Measure.prod_add, ← Measure.restrict_union hdisj measurableSet_Ioc,
      hun]

/-- **Mecke equation for the atoms with marks in `(a k, a 0]`.** -/
theorem satisfiesMecke_smallKernel (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) :
    SatisfiesMecke (smallKernel d k) (bandMeasure d α a)
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (smallMark α a k))) := by
  have hK : ∀ n, SatisfiesMecke
      (if 1 ≤ n ∧ n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0)
      (bandLaw d α a n) (if 1 ≤ n ∧ n ≤ k then bandIntensity d α a n else 0) := by
    intro n
    split_ifs with h
    · exact satisfiesMecke_band d α a n
    · exact ⟨fun F _ _ => by simp⟩
  have i1 := fun n => isSFiniteKernel_ite' (d := d) k n
  have i2 : ∀ n, SFinite (if 1 ≤ n ∧ n ≤ k then bandIntensity d α a n else 0) := fun n => by
    split_ifs <;> infer_instance
  have h := satisfiesMecke_superKernel _ (bandLaw d α a) _ hK
  rw [sum_smallIntensity hanti k] at h
  exact h

/-! ### The integrals of the weights -/

/-- `β ∫_{(a k, a 0]} z ν_α(dz) = m_{(a k, a 0]}`. -/
lemma lintegral_weightTop_smallMark (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k) (k : ℕ)
    (hk : a k ≤ a 0) :
    ∫⁻ z, weightTop β 0 z ∂(smallMark α a k) = ENNReal.ofReal (mass α β (a k) (a 0)) := by
  have e : ∀ z, (Ioc (a k) (a 0)).indicator (weightTop β 0) z = weight β (a k) (a 0) z := by
    intro z
    unfold weightTop weight
    by_cases hz : z ∈ Ioc (a k) (a 0)
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ioi (0 : ℝ) from (ha k).trans hz.1),
        indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  unfold smallMark
  rw [← lintegral_indicator measurableSet_Ioc]
  simp_rw [e]
  exact lintegral_weight hα hβ (ha k) hk

/-- `β^p ∫_{(a k, a 0]} z^p ν_α(dz) ≤ α β^p (a 0)^{p-α} / (p - α)` for `p > α`. -/
lemma lintegral_weightTop_rpow_smallMark_le (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (k : ℕ) {p : ℝ} (hp : α < p) :
    ∫⁻ z, weightTop β 0 z ^ p ∂(smallMark α a k)
      ≤ ENNReal.ofReal (α * β ^ p * a 0 ^ (p - α) / (p - α)) := by
  unfold smallMark
  calc ∫⁻ z in Ioc (a k) (a 0), weightTop β 0 z ^ p ∂(levyMeasure α)
      ≤ ∫⁻ z in Ioc (a k) (a 0), weight β 0 (a 0) z ^ p ∂(levyMeasure α) :=
        setLIntegral_mono' measurableSet_Ioc fun z hz => le_of_eq (by
          unfold weightTop weight
          rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from (ha k).trans hz.1),
            indicator_of_mem (show z ∈ Ioc 0 (a 0) from ⟨(ha k).trans hz.1, hz.2⟩)])
    _ ≤ ∫⁻ z, weight β 0 (a 0) z ^ p ∂(levyMeasure α) := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_weight_rpow_le hα hβ le_rfl hp

/-- `β^e ∫_{(a 0, ∞)} z^e ν_α(dz) = α β^e (a 0)^{e-α} / (α - e)` for `0 < e < α`. -/
lemma lintegral_weightTop_rpow_band_zero (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    {e : ℝ} (he0 : 0 < e) (he : e < α) :
    ∫⁻ z, weightTop β 0 z ^ e ∂((levyMeasure α).restrict (band a 0))
      = ENNReal.ofReal (α * β ^ e * a 0 ^ (e - α) / (α - e)) := by
  have ha0 : 0 < a 0 := ha 0
  have e1 : ∀ z, (Ioi (a 0)).indicator (fun z => weightTop β 0 z ^ e) z
      = (Ioi (a 0)).indicator (fun z => ENNReal.ofReal (β ^ e * z ^ e)) z := by
    intro z
    by_cases hz : z ∈ Ioi (a 0)
    · have hz0 : 0 < z := ha0.trans hz
      rw [indicator_of_mem hz, indicator_of_mem hz]
      unfold weightTop
      rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz0),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hβ hz0.le) he0.le, Real.mul_rpow hβ hz0.le]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have hlt : e - 1 - α < -1 := by linarith
  have hint : IntegrableOn (fun z : ℝ => α * β ^ e * z ^ (e - 1 - α)) (Ioi (a 0)) :=
    (integrableOn_Ioi_rpow_of_lt hlt ha0).const_mul _
  unfold band
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr e1,
    lintegral_indicator_rpow_levyMeasure hα _ e measurableSet_Ioi (fun z hz => ha0.trans hz),
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz =>
        mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hβ _))
          (Real.rpow_nonneg (ha0.trans hz).le _))),
    integral_const_mul, integral_Ioi_rpow_of_lt hlt ha0]
  congr 1
  rw [show e - 1 - α + 1 = e - α by ring]
  have h1 : e - α ≠ 0 := by linarith
  have h2 : α - e ≠ 0 := by linarith
  field_simp
  ring

/-! ### The moment bound (2.19) -/

/-- The rate in the bound (2.19) for cut-off levels with first level `a₀`.  It depends on
`d, α, β, a₀` and on the exponents `p ∈ (α, 2)`, `e ∈ (1, α)` only. -/
noncomputable def levelRate (d : ℕ) (α β a₀ p e : ℝ) : ℝ :=
  rate218 d (p - 1) (e - 1) (α * β ^ p * a₀ ^ (p - α) / (p - α))
    (α * β ^ e * a₀ ^ (e - α) / (α - e))

/-- **Moment bound (2.19).**  Let `1 < e < α < p < 2` with `d (p - 1) / 2 < 1`, `β ≥ 0`, and let
`a 0 ≥ a 1 ≥ … > 0` be cut-off levels.  Then for every `k` and `t ≥ 0`,
`E[u_{(a_k,∞)}(t,x)^e] ≤ 4 exp(Λ t)` with `Λ = levelRate d α β (a 0) p e`. -/
theorem lintegral_levelSol_rpow_le (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) {p e : ℝ} (he1 : 1 < e) (heα : e < α) (hαp : α < p)
    (hp2 : p < 2) (hd : (d : ℝ) * (p - 1) / 2 < 1) (k : ℕ) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    ∫⁻ ω, levelSol α β a k q ω ^ e ∂(bandMeasure d α a)
      ≤ ENNReal.ofReal (4 * Real.exp (levelRate d α β (a 0) p e * q.1)) := by
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hk0 : a k ≤ a 0 := antitone_le_zero hanti k
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ : ℝ, θ = p - 1 := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ : ℝ, θ = e - 1 := ⟨_, rfl⟩
  have hp : p = 1 + θ₁ := by rw [hθ₁]; ring
  have he : e = 1 + θ₂ := by rw [hθ₂]; ring
  have h20 : 0 < θ₂ := by linarith
  have h21 : θ₂ < θ₁ := by linarith
  have h11 : θ₁ < 1 := by linarith
  obtain ⟨Ks, hKs⟩ : ∃ K : ℝ, K = α * β ^ p * a 0 ^ (p - α) / (p - α) := ⟨_, rfl⟩
  obtain ⟨Kl, hKl⟩ : ∃ K : ℝ, K = α * β ^ e * a 0 ^ (e - α) / (α - e) := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by
    rw [hKs]
    exact div_nonneg (mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg (ha 0).le _)) (by linarith)
  have hKl0 : 0 ≤ Kl := by
    rw [hKl]
    exact div_nonneg (mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg (ha 0).le _)) (by linarith)
  have hcs : 0 ≤ mass α β (a k) (a 0) := mass_nonneg hα hβ (ha k) hk0
  have hCs := lintegral_weightTop_smallMark hα hβ ha k hk0
  have hκs : ∫⁻ z, weightTop β 0 z ^ (1 + θ₁) ∂(smallMark α a k) ≤ ENNReal.ofReal Ks := by
    rw [← hp, hKs]
    exact lintegral_weightTop_rpow_smallMark_le hα0 hβ ha k hαp
  obtain ⟨κl, hκldef⟩ : ∃ κ : ℝ≥0∞, κ = ∫⁻ z, weightTop β 0 z ^ (1 + θ₂)
      ∂((levyMeasure α).restrict (band a 0)) := ⟨_, rfl⟩
  have hκl : κl ≤ ENNReal.ofReal Kl := by
    rw [hκldef, ← he, hKl]
    exact (lintegral_weightTop_rpow_band_zero hα0 hβ ha (by linarith) heα).le
  have hd' : (d : ℝ) * θ₁ / 2 < 1 := by rw [hθ₁]; exact hd
  have hrate : levelRate d α β (a 0) p e = rate218 d θ₁ θ₂ Ks Kl := by
    rw [levelRate, ← hθ₁, ← hθ₂, ← hKs, ← hKl]
  have hmeas : Measurable fun ω : BandSpace d => levelSol α β a k q ω ^ (1 + θ₂) :=
    (measurable_levelSol α β a k q).pow_const _
  have hBKm : ∀ K, Measurable fun ω : BandSpace d =>
      BK heat (weightTop β 0) 0 (fun _ => 1) volume (mass α β (a k) (a 0)) θ₂ κl
        (smallKernel d k ω) K q := fun K => by
    have h := (measurable_BK_kernel heat (weightTop β 0) 0 (fun _ => (1 : ℝ≥0∞))
      (lam := (volume : Measure (Fin d → ℝ))) measurable_heat (measurable_weightTop β 0)
      measurable_const (mass α β (a k) (a 0)) θ₂ κl (smallKernel d k) K).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : BandSpace d => (q, ω))
    exact h
  have hpt : ∀ ω : BandSpace d,
      ∫⁻ b, levelSol α β a k q (update ω 0 b) ^ (1 + θ₂) ∂(bandLaw d α a 0)
        ≤ ⨆ K, BK heat (weightTop β 0) 0 (fun _ => 1) volume (mass α β (a k) (a 0)) θ₂ κl
            (smallKernel d k ω) K q := by
    intro ω
    have e1 : ∀ b, levelSol α β a k q (update ω 0 b)
        = sol heat (weightTop β 0) 0 (fun _ => 1) (mass α β (a k) (a 0) + massTop α β (a 0))
            (smallKernel d k ω + seqConfigKernel (Atom (Fin d → ℝ)) b) q := by
      intro b
      unfold levelSol
      rw [levelNoise_update_zero, mass_add_massTop]
    have hMb : MeckeAfter 0 (seqConfigKernel (Atom (Fin d → ℝ))) (bandLaw d α a 0)
        ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod
          ((levyMeasure α).restrict (band a 0)))) :=
      meckeAfter_of_satisfiesMecke (satisfiesMecke_band d α a 0) 0
    have h := lintegral_sol_add_rpow_le heat (weightTop β 0) 0 (fun _ => 1) hMb
      isTransitionDensity_heat (measurable_weightTop β 0) (isHarmonic_one 0)
      (mass α β (a k) (a 0)) (massTop_nonneg hα hβ (ha 0))
      (lintegral_weightTop_band_zero hα hβ ha) h20 (h21.trans h11) (smallKernel d k ω) q hq
    rw [measure_univ, one_mul, ← hκldef] at h
    simp_rw [e1]
    exact h
  have e0 : ∀ ω, levelSol α β a k q ω ^ e = levelSol α β a k q ω ^ (1 + θ₂) := fun ω => by
    rw [he]
  rw [lintegral_congr e0, hrate]
  calc ∫⁻ ω, levelSol α β a k q ω ^ (1 + θ₂) ∂(bandMeasure d α a)
      = ∫⁻ ω, ∫⁻ b, levelSol α β a k q (update ω 0 b) ^ (1 + θ₂) ∂(bandLaw d α a 0)
          ∂(bandMeasure d α a) := lintegral_infinitePi_update (bandLaw d α a) 0 hmeas
    _ ≤ ∫⁻ ω, ⨆ K, BK heat (weightTop β 0) 0 (fun _ => 1) volume (mass α β (a k) (a 0)) θ₂ κl
          (smallKernel d k ω) K q ∂(bandMeasure d α a) := lintegral_mono hpt
    _ = ⨆ K, ∫⁻ ω, BK heat (weightTop β 0) 0 (fun _ => 1) volume (mass α β (a k) (a 0)) θ₂ κl
          (smallKernel d k ω) K q ∂(bandMeasure d α a) :=
        lintegral_iSup hBKm (monotone_nat_of_le_succ fun K ω =>
          BK_le_succ heat (weightTop β 0) 0 (fun _ => 1) (mass α β (a k) (a 0)) θ₂ κl
            (smallKernel d k ω) K q)
    _ ≤ ENNReal.ofReal (4 * Real.exp (rate218 d θ₁ θ₂ Ks Kl * q.1)) :=
        iSup_le fun K => lintegral_BK_heat_le (satisfiesMecke_smallKernel hanti k)
          (measurable_weightTop β 0) hcs hCs h20 h21 h11 hd' hKs0 hκs hKl0 hκl K q hq

/-- An exponent `p` with `α < p < 2` and `d (p - 1) / 2 < 1`. -/
noncomputable def upperExponent (d : ℕ) (α : ℝ) : ℝ :=
  α + min ((2 - α) / 2) ((1 - (d : ℝ) * (α - 1) / 2) / ((d : ℝ) + 1))

lemma upperExponent_spec (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) :
    α < upperExponent d α ∧ upperExponent d α < 2
      ∧ (d : ℝ) * (upperExponent d α - 1) / 2 < 1 := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 - (d : ℝ) * (α - 1) / 2 := ⟨_, rfl⟩
  have hG0 : 0 < G := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : 0 < min ((2 - α) / 2) (G / ((d : ℝ) + 1)) :=
    lt_min (by linarith) (by positivity)
  have h1 := min_le_left ((2 - α) / 2) (G / ((d : ℝ) + 1))
  have h2 := min_le_right ((2 - α) / 2) (G / ((d : ℝ) + 1))
  have h3 : (d : ℝ) * (G / ((d : ℝ) + 1)) ≤ G := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : (d : ℝ) * min ((2 - α) / 2) (G / ((d : ℝ) + 1)) ≤ G :=
    (mul_le_mul_of_nonneg_left h2 hd0).trans h3
  unfold upperExponent
  rw [← hG]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Moment bound (2.19), under the hypotheses of Theorem 2.4.**  Let `1 < α < 2` with
`d (α - 1) / 2 < 1`, `β ≥ 0`, `1 < e < α`, and let `a 0 ≥ a 1 ≥ … > 0` be cut-off levels.  Then
`sup_k E[u_{(a_k,∞)}(t,x)^e] ≤ 4 exp(Λ t)`, where `Λ` depends on `d, α, β, a 0, e` only. -/
theorem lintegral_levelSol_rpow_le' (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) {e : ℝ} (he1 : 1 < e) (heα : e < α) (k : ℕ)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, levelSol α β a k q ω ^ e ∂(bandMeasure d α a)
      ≤ ENNReal.ofReal
        (4 * Real.exp (levelRate d α β (a 0) (upperExponent d α) e * q.1)) :=
  have h := upperExponent_spec hα2 hαd
  lintegral_levelSol_rpow_le hα hβ ha hanti he1 heα h.1 h.2.1 h.2.2 k q hq

/-- **Theorem 2.4 from the moment bound (2.19).**  The `L¹` convergence of
`u_{(a_k,∞)}(t,x)`, with the uniform integrability taken from (2.19) with `e = (1 + α) / 2`. -/
theorem tendsto_levelSol_of_218 (hα : 1 < α) (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1)
    (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k) (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    (∀ᵐ ω ∂(bandMeasure d α a),
        Tendsto (fun k => levelSolReal α β a q k ω) atTop (𝓝 (limitSol α β a q ω)))
      ∧ Tendsto (fun k => eLpNorm (levelSolReal α β a q k - limitSol α β a q) 1
          (bandMeasure d α a)) atTop (𝓝 0)
      ∧ (∀ᵐ ω ∂(bandMeasure d α a), 0 ≤ limitSol α β a q ω)
      ∧ ∫ ω, limitSol α β a q ω ∂(bandMeasure d α a) = 1 :=
  tendsto_levelSol_of_moment_bound hα hβ ha hanti q hq (p := (1 + α) / 2) (by linarith)
    ENNReal.ofReal_ne_top fun k =>
      lintegral_levelSol_rpow_le' hα hα2 hαd hβ ha hanti (by linarith) (by linarith) k q hq

/-- **The moment of order `e < α` of the limit.**  `E[u(t,x)^e] ≤ 4 exp(Λ t)` for the limit
`u(t,x) = limitSol` of the cut-off solutions, `1 < e < α`. -/
theorem lintegral_limitSol_rpow_le (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) {e : ℝ} (he1 : 1 < e) (heα : e < α) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    ∫⁻ ω, ENNReal.ofReal (limitSol α β a q ω) ^ e ∂(bandMeasure d α a)
      ≤ ENNReal.ofReal
        (4 * Real.exp (levelRate d α β (a 0) (upperExponent d α) e * q.1)) := by
  have he0 : 0 ≤ e := by linarith
  have hfm : ∀ k, Measurable fun ω : BandSpace d =>
      ENNReal.ofReal (levelSolReal α β a q k ω) ^ e := fun k =>
    (ENNReal.measurable_ofReal.comp (measurable_levelSol α β a k q).ennreal_toReal).pow_const _
  have hae : ∀ᵐ ω ∂(bandMeasure d α a), ENNReal.ofReal (limitSol α β a q ω) ^ e
      = liminf (fun k => ENNReal.ofReal (levelSolReal α β a q k ω) ^ e) atTop := by
    filter_upwards [ae_tendsto_limitSol hα hβ ha hanti q hq] with ω hω
    have h1 : Tendsto (fun k => ENNReal.ofReal (levelSolReal α β a q k ω) ^ e) atTop
        (𝓝 (ENNReal.ofReal (limitSol α β a q ω) ^ e)) :=
      ((ENNReal.continuous_rpow_const (y := e)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hω)
    exact h1.liminf_eq.symm
  rw [lintegral_congr_ae hae]
  refine (lintegral_liminf_le hfm).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
  refine (lintegral_mono fun ω => ?_).trans
    (lintegral_levelSol_rpow_le' hα hα2 hαd hβ ha hanti he1 heα k q hq)
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le he0

end StablePAM

#print axioms StablePAM.lintegral_BK_heat_le
#print axioms StablePAM.satisfiesMecke_smallKernel
#print axioms StablePAM.lintegral_levelSol_rpow_le
#print axioms StablePAM.lintegral_levelSol_rpow_le'
#print axioms StablePAM.tendsto_levelSol_of_218
#print axioms StablePAM.lintegral_limitSol_rpow_le
