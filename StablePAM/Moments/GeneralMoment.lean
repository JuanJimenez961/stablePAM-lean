/-
The moment bound (2.19) of the manuscript for a general noise.

Setting: a probability space `(Ω, P)` and a random measure `N` on `ℝ × ℝ^d × ℝ` with
`SatisfiesMecke N P (intensity d α)`.  For `1 < e < α < p < 2` with `d (p - 1) / 2 < 1`,
`β ≥ 0`, `a₀ > 0` and `t ≥ 0`:

    sup_{0 < a ≤ a₀} E[u_{(a,∞)}(t,x)^e] ≤ 4 exp(Λ t),   Λ = levelRate d α β a₀ p e

(`lintegral_cutoffSolTop_rpow_le`), and `E[u(t,x)^e] ≤ 4 exp(Λ t)` for the limit `u = solLimit`
with `a₀ = 1` (`lintegral_solLimit_rpow_le`).

Proof.  The atoms with marks `> a` are `N|_{(a,a₀]} + N|_{(a₀,∞)}`.  The moment of order `e`
is bounded by `E[sup_K BK K (N|_{(a,a₀]})]` (`MarkMoment.lintegral_sol_restrict_add_rpow_le`,
with the random first configuration `N|_{(a,a₀]}`).  The restriction `N|_{(a,a₀]}` satisfies
the Mecke equation with the restricted intensity (`satisfiesMecke_restrict`), so
`Moment218.lintegral_BK_heat_le` applies to it.
-/
import StablePAM.Solution.General
import StablePAM.Moments.MarkMoment

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

/-! ### The Mecke equation for the restriction to a set of atoms -/

section Restrict

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]
  {N : Kernel Ω (Atom X)} {P : Measure Ω} {μ : Measure (Atom X)}

/-- If `N` satisfies the Mecke equation with intensity `μ`, then the restriction of `N` to a
measurable set `A` of atoms satisfies it with intensity `μ|_A`. -/
theorem satisfiesMecke_restrict (hM : SatisfiesMecke N P μ) {A : Set (Atom X)}
    (hA : MeasurableSet A) : SatisfiesMecke (N.restrict hA) P (μ.restrict A) := by
  refine ⟨fun F hF1 hF2 => ?_⟩
  simp only [Kernel.restrict_apply] at hF1 hF2
  obtain ⟨G, hG⟩ : ∃ G : Atom X → Measure (Atom X) → ℝ≥0∞, G = fun p n =>
      A.indicator (fun p => F p (n.restrict A)) p := ⟨_, rfl⟩
  have hsA : MeasurableSet {u : Atom X × Ω | u.1 ∈ A} := hA.preimage measurable_fst
  have hG1 : Measurable fun u : Atom X × Ω => G u.1 (N u.2) := by
    have e : (fun u : Atom X × Ω => G u.1 (N u.2))
        = {u : Atom X × Ω | u.1 ∈ A}.indicator fun u => F u.1 ((N u.2).restrict A) := by
      funext u
      rw [hG]
      beta_reduce
      by_cases hu : u.1 ∈ A
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ {u : Atom X × Ω | u.1 ∈ A} from hu)]
      · rw [indicator_of_notMem hu,
          indicator_of_notMem (show u ∉ {u : Atom X × Ω | u.1 ∈ A} from hu)]
    rw [e]
    exact hF1.indicator hsA
  have hG2 : Measurable fun u : Atom X × Ω => G u.1 (N u.2 + Measure.dirac u.1) := by
    have e : (fun u : Atom X × Ω => G u.1 (N u.2 + Measure.dirac u.1))
        = {u : Atom X × Ω | u.1 ∈ A}.indicator
          fun u => F u.1 ((N u.2).restrict A + Measure.dirac u.1) := by
      funext u
      rw [hG]
      beta_reduce
      by_cases hu : u.1 ∈ A
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ {u : Atom X × Ω | u.1 ∈ A} from hu),
          restrict_add_dirac_of_mem hA _ hu]
      · rw [indicator_of_notMem hu,
          indicator_of_notMem (show u ∉ {u : Atom X × Ω | u.1 ∈ A} from hu)]
    rw [e]
    exact hF2.indicator hsA
  have e1 : ∀ ω, ∫⁻ p, F p ((N.restrict hA) ω) ∂((N.restrict hA) ω) = ∫⁻ p, G p (N ω) ∂(N ω) := by
    intro ω
    rw [Kernel.restrict_apply, hG, lintegral_indicator hA]
  have e2 : ∀ p, ∫⁻ ω, G p (N ω + Measure.dirac p) ∂P
      = A.indicator (fun p => ∫⁻ ω, F p ((N.restrict hA) ω + Measure.dirac p) ∂P) p := by
    intro p
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp]
      refine lintegral_congr fun ω => ?_
      rw [hG]
      beta_reduce
      rw [indicator_of_mem hp, restrict_add_dirac_of_mem hA _ hp, Kernel.restrict_apply]
    · rw [indicator_of_notMem hp]
      have hz : ∀ ω, G p (N ω + Measure.dirac p) = 0 := fun ω => by
        rw [hG]
        beta_reduce
        rw [indicator_of_notMem hp]
      simp [hz]
  rw [lintegral_congr e1, hM.mecke G hG1 hG2, lintegral_congr e2, lintegral_indicator hA]

end Restrict

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- The intensity `dr dy ν_α(dz)` restricted to the marks in `I`. -/
lemma intensity_restrict_markSet (d : ℕ) (α : ℝ) (I : Set ℝ) :
    (intensity d α).restrict (markSet I)
      = (volume : Measure ℝ).prod
          ((volume : Measure (Fin d → ℝ)).prod ((levyMeasure α).restrict I)) := by
  have e : markSet (X := Fin d → ℝ) I
      = (univ : Set ℝ) ×ˢ ((univ : Set (Fin d → ℝ)) ×ˢ I) := by
    ext p
    simp [markSet]
  rw [intensity, e, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_univ]

/-! ### The moment bound (2.19) for a general noise -/

/-- **Moment bound (2.19), for a general noise.**  Let `N` satisfy the Mecke equation with
intensity `dr dy ν_α(dz)` under `P`.  Let `1 < e < α < p < 2` with `d (p - 1) / 2 < 1`, `β ≥ 0`,
`0 < a ≤ a₀` and `t ≥ 0`.  Then `E[u_{(a,∞)}(t,x)^e] ≤ 4 exp(Λ t)`, where
`Λ = levelRate d α β a₀ p e` does not depend on `a`. -/
theorem lintegral_cutoffSolTop_rpow_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {a a₀ : ℝ} (ha : 0 < a) (haa : a ≤ a₀) {p e : ℝ} (he1 : 1 < e) (heα : e < α)
    (hαp : α < p) (hp2 : p < 2) (hd : (d : ℝ) * (p - 1) / 2 < 1) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    ∫⁻ ω, cutoffSolTop α β a (N ω) q ^ e ∂P
      ≤ ENNReal.ofReal (4 * Real.exp (levelRate d α β a₀ p e * q.1)) := by
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have ha₀ : 0 < a₀ := ha.trans_le haa
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ : ℝ, θ = p - 1 := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ : ℝ, θ = e - 1 := ⟨_, rfl⟩
  have hp : p = 1 + θ₁ := by rw [hθ₁]; ring
  have he : e = 1 + θ₂ := by rw [hθ₂]; ring
  have h20 : 0 < θ₂ := by linarith
  have h21 : θ₂ < θ₁ := by linarith
  have h11 : θ₁ < 1 := by linarith
  obtain ⟨Ks, hKs⟩ : ∃ K : ℝ, K = α * β ^ p * a₀ ^ (p - α) / (p - α) := ⟨_, rfl⟩
  obtain ⟨Kl, hKl⟩ : ∃ K : ℝ, K = α * β ^ e * a₀ ^ (e - α) / (α - e) := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by
    rw [hKs]
    exact div_nonneg (mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg ha₀.le _)) (by linarith)
  have hKl0 : 0 ≤ Kl := by
    rw [hKl]
    exact div_nonneg (mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg ha₀.le _)) (by linarith)
  have hd' : (d : ℝ) * θ₁ / 2 < 1 := by rw [hθ₁]; exact hd
  have hrate : levelRate d α β a₀ p e = rate218 d θ₁ θ₂ Ks Kl := by
    rw [levelRate, ← hθ₁, ← hθ₂, ← hKs, ← hKl]
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioc a a₀)) :=
    measurableSet_markSet measurableSet_Ioc
  -- the weights
  have hCs : ∫⁻ z, weightAll β z ∂((levyMeasure α).restrict (Ioc a a₀))
      = ENNReal.ofReal (mass α β a a₀) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    exact lintegral_weight hα hβ ha haa
  have hCl : ∫⁻ z in Ioi a₀, weightAll β z ∂(levyMeasure α)
      = ENNReal.ofReal (massTop α β a₀) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    exact lintegral_weightTop hα hβ ha₀
  have hκs : ∫⁻ z, weightAll β z ^ (1 + θ₁) ∂((levyMeasure α).restrict (Ioc a a₀))
      ≤ ENNReal.ofReal Ks := by
    rw [← hp, hKs]
    calc ∫⁻ z in Ioc a a₀, weightAll β z ^ p ∂(levyMeasure α)
        ≤ ∫⁻ z in Ioc a a₀, weight β 0 a₀ z ^ p ∂(levyMeasure α) :=
          setLIntegral_mono' measurableSet_Ioc fun z hz => le_of_eq (by
            unfold weight weightAll
            rw [indicator_of_mem (show z ∈ Ioc 0 a₀ from ⟨ha.trans hz.1, hz.2⟩)])
      _ ≤ ∫⁻ z, weight β 0 a₀ z ^ p ∂(levyMeasure α) := setLIntegral_le_lintegral _ _
      _ ≤ _ := lintegral_weight_rpow_le hα0 hβ le_rfl hαp
  obtain ⟨κl, hκldef⟩ : ∃ κ : ℝ≥0∞, κ = ∫⁻ z in Ioi a₀, weightAll β z ^ (1 + θ₂)
      ∂(levyMeasure α) := ⟨_, rfl⟩
  have hκl : κl ≤ ENNReal.ofReal Kl := by
    have h := lintegral_weightTop_rpow_band_zero (α := α) (β := β) (a := fun _ => a₀) hα0 hβ
      (fun _ => ha₀) (e := e) (by linarith) heα
    have e2 : ∫⁻ z in Ioi a₀, weightAll β z ^ (1 + θ₂) ∂(levyMeasure α)
        = ∫⁻ z in Ioi a₀, weightTop β 0 z ^ e ∂(levyMeasure α) :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz => by
        unfold weightTop weightAll
        rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from ha₀.trans hz), he]
    rw [hκldef, e2, hKl]
    exact h.le
  -- the Mecke equations
  have hMl : MeckeOn (afterSet (Ioi a₀) 0) N P
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))) :=
    meckeOn_of_satisfiesMecke hM _
  have hMs : SatisfiesMecke (N.restrict hA) P
      ((volume : Measure ℝ).prod
        ((volume : Measure (Fin d → ℝ)).prod ((levyMeasure α).restrict (Ioc a a₀)))) := by
    have h := satisfiesMecke_restrict hM hA
    rw [intensity_restrict_markSet] at h
    exact h
  -- the two layers
  have hmass : mass α β a a₀ + massTop α β a₀ = massTop α β a := mass_add_massTop α β a a₀
  have h1 := lintegral_sol_restrict_add_rpow_le heat (weightAll β) 0 (fun _ => 1) hA
    (measurableSet_Ioi (a := a₀)) (fun p hp hp' => not_lt.mpr hp.2 hp') hMl
    isTransitionDensity_heat (measurable_weightAll β) (isHarmonic_one 0) (mass α β a a₀)
    (massTop_nonneg hα hβ ha₀) hCl h20 (h21.trans h11) q hq
  rw [← hκldef] at h1
  have e3 : ∀ ω, (N ω).restrict (markSet (Ioc a a₀)) + (N ω).restrict (markSet (Ioi a₀))
      = (N ω).restrict (markSet (Ioi a)) := fun ω => by
    rw [add_comm]
    exact restrict_markSet_Ioi_add haa (N ω)
  simp_rw [e3, hmass, ← cutoffSolTop_eq_restrict] at h1
  have hBKm : ∀ K, Measurable fun ω : Ω =>
      BK heat (weightAll β) 0 (fun _ => 1) volume (mass α β a a₀) θ₂ κl
        ((N ω).restrict (markSet (Ioc a a₀))) K q := fun K => by
    have h := (measurable_BK_kernel heat (weightAll β) 0 (fun _ => (1 : ℝ≥0∞))
      (lam := (volume : Measure (Fin d → ℝ))) measurable_heat (measurable_weightAll β)
      measurable_const (mass α β a a₀) θ₂ κl (N.restrict hA) K).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    simp only [Function.comp_def, Kernel.restrict_apply] at h
    exact h
  have e0 : ∀ ω, cutoffSolTop α β a (N ω) q ^ e = cutoffSolTop α β a (N ω) q ^ (1 + θ₂) :=
    fun ω => by rw [he]
  rw [lintegral_congr e0, hrate]
  calc ∫⁻ ω, cutoffSolTop α β a (N ω) q ^ (1 + θ₂) ∂P
      ≤ ∫⁻ ω, ⨆ K, BK heat (weightAll β) 0 (fun _ => 1) volume (mass α β a a₀) θ₂ κl
          ((N ω).restrict (markSet (Ioc a a₀))) K q ∂P := h1
    _ = ⨆ K, ∫⁻ ω, BK heat (weightAll β) 0 (fun _ => 1) volume (mass α β a a₀) θ₂ κl
          ((N ω).restrict (markSet (Ioc a a₀))) K q ∂P :=
        lintegral_iSup hBKm (monotone_nat_of_le_succ fun K ω =>
          BK_le_succ heat (weightAll β) 0 (fun _ => 1) (mass α β a a₀) θ₂ κl _ K q)
    _ ≤ ENNReal.ofReal (4 * Real.exp (rate218 d θ₁ θ₂ Ks Kl * q.1)) := by
        refine iSup_le fun K => ?_
        have h2 := lintegral_BK_heat_le hMs (measurable_weightAll β)
          (mass_nonneg hα hβ ha haa) hCs h20 h21 h11 hd' hKs0 hκs hKl0 hκl K q hq
        simp only [Kernel.restrict_apply] at h2
        exact h2

/-- **Moment bound (2.19), for a general noise, under the hypotheses of Theorem 2.4.**  For
`1 < α < 2`, `d (α - 1) / 2 < 1`, `β ≥ 0`, `1 < e < α`, `0 < a ≤ a₀`, `t ≥ 0`:
`E[u_{(a,∞)}(t,x)^e] ≤ 4 exp(Λ t)`, where `Λ` depends on `d, α, β, a₀, e` only. -/
theorem lintegral_cutoffSolTop_rpow_le' (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {a a₀ : ℝ} (ha : 0 < a)
    (haa : a ≤ a₀) {e : ℝ} (he1 : 1 < e) (heα : e < α) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, cutoffSolTop α β a (N ω) q ^ e ∂P
      ≤ ENNReal.ofReal (4 * Real.exp (levelRate d α β a₀ (upperExponent d α) e * q.1)) :=
  have h := upperExponent_spec (d := d) hα2 hαd
  lintegral_cutoffSolTop_rpow_le hM hα hβ ha haa he1 heα h.1 h.2.1 h.2.2 q hq

/-- **The moment of order `e < α` of the solution.**  For the limit `u(t,x) = solLimit` of the
cut-off solutions and `1 < e < α`: `E[u(t,x)^e] ≤ 4 exp(Λ t)`, with
`Λ = levelRate d α β 1 (upperExponent d α) e`. -/
theorem lintegral_solLimit_rpow_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {e : ℝ} (he1 : 1 < e)
    (heα : e < α) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, ENNReal.ofReal (solLimit N α β P q ω) ^ e ∂P
      ≤ ENNReal.ofReal (4 * Real.exp (levelRate d α β 1 (upperExponent d α) e * q.1)) := by
  have he0 : 0 ≤ e := by linarith
  have hle1 : ∀ k, invLevel k ≤ 1 := fun k => by
    have h := antitone_le_zero invLevel_anti k
    have h0 : invLevel 0 = 1 := by simp [invLevel]
    rw [h0] at h
    exact h
  have hfm : ∀ k, Measurable fun ω : Ω =>
      ENNReal.ofReal (seqSolReal N α β invLevel q k ω) ^ e := fun k =>
    (ENNReal.measurable_ofReal.comp
      (measurable_seqSol N α β invLevel q k).ennreal_toReal).pow_const _
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (solLimit N α β P q ω) ^ e
      = liminf (fun k => ENNReal.ofReal (seqSolReal N α β invLevel q k ω) ^ e) atTop := by
    filter_upwards [ae_tendsto_seqLimit (N := N) (P := P) (b := invLevel) (q := q) hM hα hβ
      invLevel_pos invLevel_anti hq] with ω hω
    have h1 : Tendsto (fun k => ENNReal.ofReal (seqSolReal N α β invLevel q k ω) ^ e) atTop
        (𝓝 (ENNReal.ofReal (solLimit N α β P q ω) ^ e)) :=
      ((ENNReal.continuous_rpow_const (y := e)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hω)
    exact h1.liminf_eq.symm
  rw [lintegral_congr_ae hae]
  refine (lintegral_liminf_le hfm).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
  refine (lintegral_mono fun ω => ?_).trans
    (lintegral_cutoffSolTop_rpow_le' hM hα hα2 hαd hβ (invLevel_pos k) (hle1 k) he1 heα q hq)
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le he0

/-- **Existence, with the moment bound.**  For `1 < α < 2`, `d (α - 1) / 2 < 1`, `β ≥ 0`:
there are a probability space, a noise `N` with intensity `dr dy ν_α(dz)`, and for every
`(t,x)` with `t ≥ 0` a random variable `u(t,x) ≥ 0` with `E[u(t,x)] = 1`,
`u_{(a,∞)}(t,x) → u(t,x)` in `L¹` as `a ↓ 0`, and `E[u(t,x)^e] ≤ 4 exp(Λ_e t)` for `1 < e < α`. -/
theorem exists_solution_moment (d : ℕ) {α β : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin d → ℝ)))
      (u : ℝ × (Fin d → ℝ) → Ω → ℝ),
      IsProbabilityMeasure P ∧ SatisfiesMecke N P (intensity d α) ∧
      ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 →
        Tendsto (fun a => eLpNorm (fun ω => (cutoffSolTop α β a (N ω) q).toReal - u q ω) 1 P)
            (𝓝[>] 0) (𝓝 0)
          ∧ Integrable (u q) P ∧ (∀ᵐ ω ∂P, 0 ≤ u q ω) ∧ ∫ ω, u q ω ∂P = 1
          ∧ ∀ e : ℝ, 1 < e → e < α → ∫⁻ ω, ENNReal.ofReal (u q ω) ^ e ∂P
              ≤ ENNReal.ofReal
                (4 * Real.exp (levelRate d α β 1 (upperExponent d α) e * q.1)) := by
  obtain ⟨Ω, mΩ, P, N, hP, hN, hM⟩ := exists_poisson d α
  refine ⟨Ω, mΩ, P, N, fun q => solLimit N α β P q, hP, hM, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := tendsto_cutoffSolTop hM hα hα2 hαd hβ q hq
  exact ⟨h1, h2, h3, h4, fun e he1 heα =>
    lintegral_solLimit_rpow_le hM hα hα2 hαd hβ he1 heα q hq⟩

/-! ### The bound (2.19) in the form of the manuscript: uniform in `0 < β ≤ 1` -/

lemma momentRate_mono {θ K K' : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K') (hd : (d : ℝ) * θ / 2 < 1) :
    momentRate d θ K ≤ momentRate d θ K' := by
  unfold momentRate
  have hΓ : 0 < Real.Gamma (1 - (d : ℝ) * θ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hx : 0 < 1 - (d : ℝ) * θ / 2 := by linarith
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  nlinarith

lemma rate218_mono {θ₁ θ₂ Ks Ks' Kl Kl' : ℝ} (hd1 : (d : ℝ) * θ₁ / 2 < 1)
    (hd2 : (d : ℝ) * θ₂ / 2 < 1) (hKs : 0 ≤ Ks) (hKs' : Ks ≤ Ks') (hKl : 0 ≤ Kl)
    (hKl' : Kl ≤ Kl') : rate218 d θ₁ θ₂ Ks Kl ≤ rate218 d θ₁ θ₂ Ks' Kl' := by
  unfold rate218
  have h1 := momentRate_mono (d := d) hKs hKs' hd1
  have h2 := momentRate_mono (d := d) (K' := 4 * Ks') (by linarith : (0 : ℝ) ≤ 4 * Ks)
    (by linarith) hd1
  have h3 := momentRate_mono (d := d) (K' := 2 * Kl') (by linarith : (0 : ℝ) ≤ 2 * Kl)
    (by linarith) hd2
  linarith

lemma levelRate_nonneg {α β a₀ p e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha₀ : 0 < a₀) (he : e < α)
    (hαp : α < p) (hd : (d : ℝ) * (p - 1) / 2 < 1) :
    0 ≤ levelRate d α β a₀ p e := by
  have hd2 : (d : ℝ) * (e - 1) / 2 < 1 := by
    have : (d : ℝ) * (e - 1) ≤ (d : ℝ) * (p - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    linarith
  have hKs : 0 ≤ α * β ^ p * a₀ ^ (p - α) / (p - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg ha₀.le _)) (by linarith)
  have hKl : 0 ≤ α * β ^ e * a₀ ^ (e - α) / (α - e) :=
    div_nonneg (mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg ha₀.le _)) (by linarith)
  unfold levelRate rate218
  have h1 := momentRate_pos (d := d) hKs hd
  have h2 := momentRate_pos (d := d) (by linarith : (0 : ℝ) ≤ 4 * (α * β ^ p * a₀ ^ (p - α) /
    (p - α))) hd
  have h3 := momentRate_pos (d := d) (by linarith : (0 : ℝ) ≤ 2 * (α * β ^ e * a₀ ^ (e - α) /
    (α - e))) hd2
  linarith

lemma levelRate_mono_coupling {α β b a₀ p e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ1 : β ≤ b) (ha₀ : 0 < a₀)
    (he : e < α) (hαp : α < p) (he1 : 1 < e) (hd : (d : ℝ) * (p - 1) / 2 < 1) :
    levelRate d α β a₀ p e ≤ levelRate d α b a₀ p e := by
  have hd2 : (d : ℝ) * (e - 1) / 2 < 1 := by
    have : (d : ℝ) * (e - 1) ≤ (d : ℝ) * (p - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    linarith
  have hp0 : 0 ≤ p := by linarith
  have he0 : 0 ≤ e := by linarith
  have hbp := Real.rpow_le_rpow hβ hβ1 hp0
  have hbe := Real.rpow_le_rpow hβ hβ1 he0
  have hA : 0 ≤ a₀ ^ (p - α) := Real.rpow_nonneg ha₀.le _
  have hB : 0 ≤ a₀ ^ (e - α) := Real.rpow_nonneg ha₀.le _
  unfold levelRate
  refine rate218_mono hd hd2 ?_ ?_ ?_ ?_
  · exact div_nonneg (mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hβ _)) hA) (by linarith)
  · refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbp hα) hA
  · exact div_nonneg (mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hβ _)) hB) (by linarith)
  · refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe hα) hB

/-- For `0 ≤ β ≤ 1`, the rate for `β` is at most the rate for `β = 1`. -/
lemma levelRate_le_one {α β a₀ p e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha₀ : 0 < a₀)
    (he : e < α) (hαp : α < p) (he1 : 1 < e) (hd : (d : ℝ) * (p - 1) / 2 < 1) :
    levelRate d α β a₀ p e ≤ levelRate d α 1 a₀ p e :=
  levelRate_mono_coupling hα hβ hβ1 ha₀ he hαp he1 hd

/-- The constant of (2.19): `C(d, α, q, T) = 8 exp(Λ T)`, `Λ = levelRate d α 1 1 p q`, with
`p = upperExponent d α`. -/
noncomputable def momentConst (d : ℕ) (α q T : ℝ) : ℝ :=
  8 * Real.exp (levelRate d α 1 1 (upperExponent d α) q * T)

/-- **(2.19) in the form of the manuscript, for a general noise.**  Let `N` satisfy the Mecke
equation with intensity `dr dy ν_α(dz)`, `1 < α < 2`, `d (α - 1) / 2 < 1`, `1 < q < α`, `T ≥ 0`.
Then for all `0 ≤ β ≤ 1`, `0 < a ≤ 1`, `0 ≤ r ≤ T` and `x`:
`E[u_{(a,∞)}(r,x)^q] + E[u^{(β)}(r,x)^q] ≤ C(d, α, q, T)`, with `C = momentConst d α q T`. -/
theorem moments_uniform_bounded_coupling (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) {e : ℝ} (he1 : 1 < e) (heα : e < α) {T : ℝ}
    {β b : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ b) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T) (x : Fin d → ℝ) :
    ∫⁻ ω, cutoffSolTop α β a (N ω) (r, x) ^ e ∂P
        + ∫⁻ ω, ENNReal.ofReal (solLimit N α β P (r, x) ω) ^ e ∂P
      ≤ ENNReal.ofReal (8 * Real.exp (levelRate d α b 1 (upperExponent d α) e * T)) := by
  obtain ⟨hp, hp2, hpd⟩ := upperExponent_spec (d := d) hα2 hαd
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hL := levelRate_mono_coupling (d := d) hα0 hβ hβ1 one_pos heα hp he1 hpd
  have hL0 := levelRate_nonneg (d := d) (β := b) hα0 (hβ.trans hβ1) one_pos heα hp hpd
  have hexp : Real.exp (levelRate d α β 1 (upperExponent d α) e * r)
      ≤ Real.exp (levelRate d α b 1 (upperExponent d α) e * T) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hL hr).trans
      (mul_le_mul_of_nonneg_left hrT hL0))
  have h1 := lintegral_cutoffSolTop_rpow_le' (N := N) (P := P) hM hα hα2 hαd hβ ha ha1 he1 heα
    (r, x) hr
  have h2 := lintegral_solLimit_rpow_le (N := N) (P := P) hM hα hα2 hαd hβ he1 heα (r, x) hr
  have hb : ENNReal.ofReal (4 * Real.exp (levelRate d α β 1 (upperExponent d α) e * (r, x).1))
      ≤ ENNReal.ofReal (4 * Real.exp (levelRate d α b 1 (upperExponent d α) e * T)) :=
    ENNReal.ofReal_le_ofReal (by simp only []; linarith)
  refine (add_le_add (h1.trans hb) (h2.trans hb)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem moments_uniform (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) {e : ℝ} (he1 : 1 < e) (heα : e < α) {T : ℝ}
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T) (x : Fin d → ℝ) :
    ∫⁻ ω, cutoffSolTop α β a (N ω) (r, x) ^ e ∂P
        + ∫⁻ ω, ENNReal.ofReal (solLimit N α β P (r, x) ω) ^ e ∂P
      ≤ ENNReal.ofReal (momentConst d α e T) :=
  moments_uniform_bounded_coupling hM hα hα2 hαd he1 heα hβ hβ1 ha ha1 hr hrT x

end StablePAM

#print axioms StablePAM.satisfiesMecke_restrict
#print axioms StablePAM.lintegral_cutoffSolTop_rpow_le
#print axioms StablePAM.lintegral_cutoffSolTop_rpow_le'
#print axioms StablePAM.lintegral_solLimit_rpow_le
#print axioms StablePAM.exists_solution_moment
#print axioms StablePAM.moments_uniform
