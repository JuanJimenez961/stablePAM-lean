/-
Conditional moments of order `p > α` given the atoms with marks `> 1`
(the analogue of [BCL23, Lemma 8.1]).

Setting: `N` satisfies the Mecke equation with intensity `dr dy ν_α(dz)` under `P`.
Write `N_> = N|_{marks > 1}` for the large atoms.  For `α < p < 2`, `β ≥ 0`, `0 < a ≤ 1` and
every measurable `f ≥ 0` of the large atoms:

    E[f(N_>) u_{(a,∞)}(t,x)^p] ≤ E[f(N_>) Mₚ(N_>)(t,x)],

where `Mₚ(m)(t,x) = sup_K BK_K(m)(t,x)` is the least solution of

    B(q) = u_m(q)^p + κₚ ∫_0^{q.1} ∫ Z_m((r,v); q)^p B(r,v) dv dr,
    u_m = solution driven by the atoms of m with compensator massTop α β 1,
    κₚ = α β^p / (p - α) ≥ ∫_{(a,1]} (β z)^p ν_α(dz).

The right side does not depend on `a`.  The same bound holds for the limit `u = solLimit`
(Fatou).  This is the statement "the conditional moment of order `p` given `N_>` is bounded
by a functional of `N_>`, uniformly in `a`".

Proof.  Change the measure to `P_f = f(N_>) · P`.  The density depends only on the atoms with
marks `> 1`, so `N` still satisfies the Mecke equation on the atoms with marks in `(a,1]`
(`MeckeOn.withDensity`).  Apply `MarkMoment.lintegral_sol_restrict_add_rpow_le` with the random
first configuration `N_>` and the added noise `N|_{(a,1]}`, and enlarge
`κ = ∫_{(a,1]} (β z)^p ν_α(dz)` to `κₚ` (`BK_mono_kappa`).
-/
import StablePAM.Moments.GeneralMoment

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

section Mono

variable {X : Type*} [MeasurableSpace X] (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ)
  (g : ℝ × X → ℝ≥0∞) (lam : Measure X)

/-- The Picard iterates `BK` are monotone in the constant `κ`. -/
lemma BK_mono_kappa (cs θ : ℝ) {κ κ' : ℝ≥0∞} (hκ : κ ≤ κ') (m : Measure (Atom X)) (K : ℕ)
    (q : ℝ × X) : BK ρ w t₀ g lam cs θ κ m K q ≤ BK ρ w t₀ g lam cs θ κ' m K q := by
  induction K generalizing q with
  | zero => exact le_rfl
  | succ K ih =>
    rw [BK_succ, BK_succ]
    exact add_le_add le_rfl (mul_le_mul' hκ (lintegral_mono fun r => lintegral_mono fun v =>
      mul_le_mul' le_rfl (ih (r, v))))

end Mono

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- `κₚ = α β^p / (p - α)`, an upper bound for `∫_{(a,1]} (β z)^p ν_α(dz)`, `0 < a`. -/
noncomputable def condKappa (α β p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (α * β ^ p / (p - α))

/-- `Mₚ(m)(q) = sup_K BK_K(m)(q)`: the bound for the conditional moment of order `p` given the
configuration `m` of large atoms. -/
noncomputable def condMoment (α β p : ℝ) (m : Measure (Atom (Fin d → ℝ)))
    (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ K, BK heat (weightAll β) 0 (fun _ => 1) volume (massTop α β 1) (p - 1) (condKappa α β p)
    m K q

omit [IsProbabilityMeasure P] in
lemma measurable_condMoment (α β p : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Measurable fun ω : Ω => condMoment α β p ((N ω).restrict (markSet (Ioi 1))) q := by
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have hBK : ∀ K, Measurable fun ω : Ω =>
      BK heat (weightAll β) 0 (fun _ => 1) volume (massTop α β 1) (p - 1) (condKappa α β p)
        ((N ω).restrict (markSet (Ioi 1))) K q := fun K => by
    have h := (measurable_BK_kernel heat (weightAll β) 0 (fun _ => (1 : ℝ≥0∞))
      (lam := (volume : Measure (Fin d → ℝ))) measurable_heat (measurable_weightAll β)
      measurable_const (massTop α β 1) (p - 1) (condKappa α β p) (N.restrict hA) K).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    simp only [Function.comp_def, Kernel.restrict_apply] at h
    exact h
  unfold condMoment
  exact Measurable.iSup hBK

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma measurable_largeAtoms {f : Measure (Atom (Fin d → ℝ)) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω : Ω => f ((N ω).restrict (markSet (Ioi 1))) := by
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have h := hf.comp (N.restrict hA).measurable
  simp only [Function.comp_def, Kernel.restrict_apply] at h
  exact h

/-- **Conditional moment of order `p > α` given the large atoms, uniform in the cut-off.**
For `α < p < 2`, `β ≥ 0`, `0 < a ≤ 1`, `t ≥ 0` and measurable `f ≥ 0`:
`E[f(N_>) u_{(a,∞)}(t,x)^p] ≤ E[f(N_>) Mₚ(N_>)(t,x)]`, `N_> = N|_{marks > 1}`. -/
theorem lintegral_mul_cutoffSolTop_rpow_le_cond (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {p : ℝ} (hαp : α < p)
    (hp2 : p < 2) {f : Measure (Atom (Fin d → ℝ)) → ℝ≥0∞} (hf : Measurable f)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, f ((N ω).restrict (markSet (Ioi 1))) * cutoffSolTop α β a (N ω) q ^ p ∂P
      ≤ ∫⁻ ω, f ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) q ∂P := by
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have h0 : 0 < p - 1 := by linarith
  have h1 : p - 1 < 1 := by linarith
  have hp : 1 + (p - 1) = p := by ring
  have hH := measurable_largeAtoms (N := N) hf
  -- the Mecke equation for the atoms with marks in `(a,1]`, under `f(N_>) · P`
  have hM0 : MeckeOn (afterSet (Ioc a 1) 0) N P
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))) :=
    meckeOn_of_satisfiesMecke hM _
  have hM1 := hM0.withDensity (fun m => f (m.restrict (markSet (Ioi 1)))) hH
    (fun ω p hp => congrArg f (restrict_add_dirac_of_notMem hA _ fun hpA => not_lt.mpr hp.1.2 hpA))
  have hCl : ∫⁻ z in Ioc a 1, weightAll β z ∂(levyMeasure α)
      = ENNReal.ofReal (mass α β a 1) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    exact lintegral_weight hα hβ ha ha1
  have h := lintegral_sol_restrict_add_rpow_le heat (weightAll β) 0 (fun _ => 1)
    (P := P.withDensity fun ω => f ((N ω).restrict (markSet (Ioi 1)))) hA
    (measurableSet_Ioc (a := a) (b := 1)) (fun p hp hp' => not_lt.mpr hp'.2 hp) hM1
    isTransitionDensity_heat (measurable_weightAll β) (isHarmonic_one 0) (massTop α β 1)
    (mass_nonneg hα hβ ha ha1) hCl h0 h1 q hq
  have hmass : massTop α β 1 + mass α β a 1 = massTop α β a := by
    rw [add_comm]
    exact mass_add_massTop α β a 1
  have e3 : ∀ ω, (N ω).restrict (markSet (Ioi 1)) + (N ω).restrict (markSet (Ioc a 1))
      = (N ω).restrict (markSet (Ioi a)) := fun ω => restrict_markSet_Ioi_add ha1 (N ω)
  simp_rw [e3, hmass, ← cutoffSolTop_eq_restrict, hp] at h
  -- enlarge `κ`
  have hκ : ∫⁻ z in Ioc a 1, weightAll β z ^ p ∂(levyMeasure α) ≤ condKappa α β p := by
    calc ∫⁻ z in Ioc a 1, weightAll β z ^ p ∂(levyMeasure α)
        ≤ ∫⁻ z in Ioc a 1, weight β 0 1 z ^ p ∂(levyMeasure α) :=
          setLIntegral_mono' measurableSet_Ioc fun z hz => le_of_eq (by
            unfold weight weightAll
            rw [indicator_of_mem (show z ∈ Ioc 0 1 from ⟨ha.trans hz.1, hz.2⟩)])
      _ ≤ ∫⁻ z, weight β 0 1 z ^ p ∂(levyMeasure α) := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (α * β ^ p * (1 : ℝ) ^ (p - α) / (p - α)) :=
          lintegral_weight_rpow_le hα0 hβ le_rfl hαp
      _ = condKappa α β p := by rw [Real.one_rpow, mul_one, condKappa]
  have hU : Measurable fun ω : Ω => cutoffSolTop α β a (N ω) q ^ p :=
    (measurable_cutoffSolTop_at α β a q).pow_const p
  have hB := measurable_condMoment (N := N) α β p q
  have e1 : ∫⁻ ω, f ((N ω).restrict (markSet (Ioi 1))) * cutoffSolTop α β a (N ω) q ^ p ∂P
      = ∫⁻ ω, cutoffSolTop α β a (N ω) q ^ p
          ∂(P.withDensity fun ω => f ((N ω).restrict (markSet (Ioi 1)))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hH hU]
    rfl
  have e2 : ∫⁻ ω, f ((N ω).restrict (markSet (Ioi 1)))
        * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) q ∂P
      = ∫⁻ ω, condMoment α β p ((N ω).restrict (markSet (Ioi 1))) q
          ∂(P.withDensity fun ω => f ((N ω).restrict (markSet (Ioi 1)))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hH hB]
    rfl
  rw [e1, e2]
  refine h.trans (lintegral_mono fun ω => iSup_mono fun K => ?_)
  exact BK_mono_kappa heat (weightAll β) 0 (fun _ => 1) volume (massTop α β 1) (p - 1) hκ _ K q

/-- **The same bound for the limit `u = solLimit`.**
`E[f(N_>) u(t,x)^p] ≤ E[f(N_>) Mₚ(N_>)(t,x)]` for `α < p < 2`. -/
theorem lintegral_mul_solLimit_rpow_le_cond (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {p : ℝ} (hαp : α < p) (hp2 : p < 2)
    {f : Measure (Atom (Fin d → ℝ)) → ℝ≥0∞} (hf : Measurable f) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    ∫⁻ ω, f ((N ω).restrict (markSet (Ioi 1))) * ENNReal.ofReal (solLimit N α β P q ω) ^ p ∂P
      ≤ ∫⁻ ω, f ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) q ∂P := by
  have hp0 : 0 ≤ p := by linarith
  have hle1 : ∀ k, invLevel k ≤ 1 := fun k => by
    have h := antitone_le_zero invLevel_anti k
    have h0 : invLevel 0 = 1 := by simp [invLevel]
    rw [h0] at h
    exact h
  have hH := measurable_largeAtoms (N := N) hf
  have hfm : ∀ k, Measurable fun ω : Ω => f ((N ω).restrict (markSet (Ioi 1)))
      * ENNReal.ofReal (seqSolReal N α β invLevel q k ω) ^ p := fun k =>
    hH.mul ((ENNReal.measurable_ofReal.comp
      (measurable_seqSol N α β invLevel q k).ennreal_toReal).pow_const _)
  have hae : ∀ᵐ ω ∂P, f ((N ω).restrict (markSet (Ioi 1)))
        * ENNReal.ofReal (solLimit N α β P q ω) ^ p
      ≤ liminf (fun k => f ((N ω).restrict (markSet (Ioi 1)))
          * ENNReal.ofReal (seqSolReal N α β invLevel q k ω) ^ p) atTop := by
    filter_upwards [ae_tendsto_seqLimit (N := N) (P := P) (b := invLevel) (q := q) hM hα hβ
      invLevel_pos invLevel_anti hq] with ω hω
    have h1 : Tendsto (fun k => ENNReal.ofReal (seqSolReal N α β invLevel q k ω) ^ p) atTop
        (𝓝 (ENNReal.ofReal (solLimit N α β P q ω) ^ p)) :=
      ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hω)
    by_cases hL : ENNReal.ofReal (solLimit N α β P q ω) ^ p = 0
    · rw [hL, mul_zero]
      exact zero_le
    · exact (ENNReal.Tendsto.const_mul h1 (Or.inl hL)).liminf_eq.symm.le
  refine (lintegral_mono_ae hae).trans ((lintegral_liminf_le hfm).trans ?_)
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
  refine (lintegral_mono fun ω => mul_le_mul' le_rfl ?_).trans
    (lintegral_mul_cutoffSolTop_rpow_le_cond hM hα hβ (invLevel_pos k) (hle1 k) hαp hp2 hf q hq)
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0

end StablePAM
