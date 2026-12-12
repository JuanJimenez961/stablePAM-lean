/-
The cut-off solution in a medium: moments of order `1 + θ` when the atoms of a second,
deterministic configuration `m` are kept fixed.

Setting.  `m` is a fixed configuration, `N` is a random measure, and the solution is
`sol (cs + cl) (m + N)`.  Write `u_m = sol cs m` and `Z_m(a; q) = solK cs m a q` for the solution
and the point-to-point kernel of the configuration `m` alone.

* `MeckeAfter t₀ N P μ`: the Mecke equation for functions of the atoms after time `t₀`, under an
  arbitrary measure `P`.  It is stable under a change of measure by a density that does not
  depend on the atoms after `t₀` (`MeckeAfter.withDensity`); this replaces the independence of
  the noise before and after `t₀`.
* `lintegral_solK_mul_sol_le`: `∫ Z_m((s,y); q) u_m(s,y) dy ≤ u_m(q)` (composition).
* `sol_add_le_iSup_solL`: expansion of `sol (cs + cl) (m + m')` at the last atom of `m'`.
* `lintegral_sol_add_le`: `E[sol (cs + cl) (m + N)(q)] ≤ P(Ω) u_m(q)`.
* `lintegral_sol_add_rpow_le`: `E[sol (cs + cl) (m + N)(q)^{1+θ}] ≤ P(Ω) sup_K BK K (q)`, where
  `BK (K+1) (q) = u_m(q)^{1+θ} + κ ∫_{t₀}^{q.1} ∫ Z_m((r,v); q)^{1+θ} BK K (r,v) dv dr`.
-/
import StablePAM.Moments.Spine

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### The Mecke equation after time `t₀` -/

/-- The Mecke equation for the functions that vanish at the atoms with time `≤ t₀`. -/
structure MeckeAfter (t₀ : ℝ) (N : Kernel Ω (Atom X)) (P : Measure Ω) (μ : Measure (Atom X)) :
    Prop where
  mecke : ∀ F : Atom X → Measure (Atom X) → ℝ≥0∞, (∀ p m, p.1 ≤ t₀ → F p m = 0) →
    Measurable (fun u : Atom X × Ω => F u.1 (N u.2)) →
    Measurable (fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1)) →
    ∫⁻ ω, ∫⁻ p, F p (N ω) ∂(N ω) ∂P = ∫⁻ p, ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P ∂μ

variable {N : Kernel Ω (Atom X)} {P : Measure Ω} {μ : Measure (Atom X)}

lemma meckeAfter_of_satisfiesMecke (h : SatisfiesMecke N P μ) (t₀ : ℝ) : MeckeAfter t₀ N P μ :=
  ⟨fun F _ h1 h2 => h.mecke F h1 h2⟩

lemma MeckeAfter.mono {t₀ t₁ : ℝ} (h : MeckeAfter t₀ N P μ) (h01 : t₀ ≤ t₁) :
    MeckeAfter t₁ N P μ :=
  ⟨fun F hF h1 h2 => h.mecke F (fun p m hp => hF p m (hp.trans h01)) h1 h2⟩

lemma withDensity_univ (f : Ω → ℝ≥0∞) : (P.withDensity f) univ = ∫⁻ ω, f ω ∂P := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Change of measure by a density that does not depend on the atoms after time `t₀`. -/
theorem MeckeAfter.withDensity [IsSFiniteKernel N] {t₀ : ℝ} (h : MeckeAfter t₀ N P μ)
    (H : Measure (Atom X) → ℝ≥0∞) (hH : Measurable fun ω => H (N ω))
    (hinv : ∀ ω p, t₀ < p.1 → H (N ω + Measure.dirac p) = H (N ω)) :
    MeckeAfter t₀ N (P.withDensity fun ω => H (N ω)) μ := by
  refine ⟨fun F hF hF1 hF2 => ?_⟩
  have hin : Measurable fun ω => ∫⁻ p, F p (N ω) ∂(N ω) := by
    have h0 := hF1.comp (measurable_swap : Measurable fun v : Ω × Atom X => (v.2, v.1))
    exact Measurable.lintegral_kernel_prod_right' (κ := N)
      (f := fun v : Ω × Atom X => F v.2 (N v.1)) h0
  rw [lintegral_withDensity_eq_lintegral_mul _ hH hin]
  have e1 : ∀ ω, ((fun ω => H (N ω)) * fun ω => ∫⁻ p, F p (N ω) ∂(N ω)) ω
      = ∫⁻ p, H (N ω) * F p (N ω) ∂(N ω) := by
    intro ω
    have hm : Measurable fun p : Atom X => F p (N ω) := by
      have h0 := hF1.comp (measurable_id.prodMk measurable_const :
        Measurable fun p : Atom X => (p, ω))
      exact h0
    simp only [Pi.mul_apply]
    rw [lintegral_const_mul _ hm]
  simp_rw [e1]
  have hpt : ∀ (p : Atom X) (ω : Ω), H (N ω + Measure.dirac p) * F p (N ω + Measure.dirac p)
      = H (N ω) * F p (N ω + Measure.dirac p) := by
    intro p ω
    rcases le_or_gt p.1 t₀ with hp | hp
    · rw [hF p _ hp, mul_zero, mul_zero]
    · rw [hinv ω p hp]
  have hG1 : Measurable fun u : Atom X × Ω => H (N u.2) * F u.1 (N u.2) :=
    (hH.comp measurable_snd).mul hF1
  have hG2 : Measurable fun u : Atom X × Ω =>
      H (N u.2 + Measure.dirac u.1) * F u.1 (N u.2 + Measure.dirac u.1) := by
    have : (fun u : Atom X × Ω =>
        H (N u.2 + Measure.dirac u.1) * F u.1 (N u.2 + Measure.dirac u.1))
        = fun u => H (N u.2) * F u.1 (N u.2 + Measure.dirac u.1) :=
      funext fun u => hpt u.1 u.2
    rw [this]
    exact (hH.comp measurable_snd).mul hF2
  rw [h.mecke (fun p m => H m * F p m) (fun p m hp => by rw [hF p m hp, mul_zero]) hG1 hG2]
  refine lintegral_congr fun p => ?_
  have hm : Measurable fun ω => F p (N ω + Measure.dirac p) := by
    have h0 := hF2.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω))
    exact h0
  rw [lintegral_withDensity_eq_lintegral_mul _ hH hm]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  exact hpt p ω

variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)

/-! ### The point-to-point kernel and its measurability in the starting point -/

/-- `solK c m (s,y) q`: the solution started from the point `(s, y)`, at the configuration `m`.
For the heat kernel this is `𝒵(s, y; q)`. -/
noncomputable def solK (c : ℝ) (m : Measure (Atom X)) (a : ℝ × X) (q : ℝ × X) : ℝ≥0∞ :=
  sol ρ w a.1 (kprof ρ a.1 a.2) c m q

lemma measurable_link_param (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) :
    Measurable fun u : (ℝ × (ℝ × X)) × Atom X => link ρ w u.1.1 u.1.2 u.2 := by
  unfold link
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  · have h1 : Measurable fun u : (ℝ × (ℝ × X)) × Atom X =>
        (u.1.2.1 - u.2.1, u.1.2.2, u.2.2.1) := by fun_prop
    have h2 : Measurable fun u : (ℝ × (ℝ × X)) × Atom X => u.2.2.2 := by fun_prop
    exact (hw.comp h2).mul (hρ.comp h1)

lemma measurable_chainK_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] (n : ℕ) :
    Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω =>
      chain ρ w u.1.1.1 (kprof ρ u.1.1.1 u.1.1.2) (N u.2) n u.1.2 := by
  induction n with
  | zero =>
    have h := hρ.comp (by fun_prop : Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω =>
      (u.1.2.1 - u.1.1.1, u.1.2.2, u.1.1.2))
    exact h
  | succ n ih =>
    have hf : Measurable fun v : (((ℝ × X) × (ℝ × X)) × Ω) × Atom X =>
        link ρ w v.1.1.1.1 v.1.1.2 v.2
          * chain ρ w v.1.1.1.1 (kprof ρ v.1.1.1.1 v.1.1.1.2) (N v.1.2) n (v.2.1, v.2.2.1) := by
      have h1 := (measurable_link_param ρ w hρ hw).comp
        (by fun_prop : Measurable fun v : (((ℝ × X) × (ℝ × X)) × Ω) × Atom X =>
          ((v.1.1.1.1, v.1.1.2), v.2))
      have h2 := ih.comp
        (by fun_prop : Measurable fun v : (((ℝ × X) × (ℝ × X)) × Ω) × Atom X =>
          ((v.1.1.1, (v.2.1, v.2.2.1)), v.1.2))
      exact h1.mul h2
    have := Measurable.lintegral_kernel_prod_right' (κ := N.comap Prod.snd measurable_snd) hf
    simpa only [chain, Kernel.comap_apply] using this

lemma measurable_solK_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (c : ℝ) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] :
    Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω => solK ρ w c (N u.2) u.1.1 u.1.2 := by
  unfold solK sol
  exact (by fun_prop : Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω =>
      ENNReal.ofReal (Real.exp (-(c * (u.1.2.1 - u.1.1.1))))).mul
    (Measurable.tsum fun n => measurable_chainK_kernel ρ w hρ hw N n)

lemma measurable_solNK_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (c : ℝ) (n : ℕ) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] :
    Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω =>
      solN ρ w u.1.1.1 (kprof ρ u.1.1.1 u.1.1.2) c n (N u.2) u.1.2 := by
  unfold solN
  exact (by fun_prop : Measurable fun u : ((ℝ × X) × (ℝ × X)) × Ω =>
      ENNReal.ofReal (Real.exp (-(c * (u.1.2.1 - u.1.1.1))))).mul
    (Finset.measurable_sum _ fun k _ => measurable_chainK_kernel ρ w hρ hw N k)

lemma measurable_solK (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (c : ℝ) (m : Measure (Atom X)) [SFinite m] :
    Measurable fun u : (ℝ × X) × (ℝ × X) => solK ρ w c m u.1 u.2 := by
  have h := (measurable_solK_kernel ρ w hρ hw c (Kernel.const Unit m)).comp
    (measurable_id.prodMk measurable_const :
      Measurable fun u : (ℝ × X) × (ℝ × X) => (u, ()))
  simp only [Function.comp_def, Kernel.const_apply] at h
  exact h

lemma measurable_solNK (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (c : ℝ) (n : ℕ) (m : Measure (Atom X)) [SFinite m] :
    Measurable fun u : (ℝ × X) × (ℝ × X) => solN ρ w u.1.1 (kprof ρ u.1.1 u.1.2) c n m u.2 := by
  have h := (measurable_solNK_kernel ρ w hρ hw c n (Kernel.const Unit m)).comp
    (measurable_id.prodMk measurable_const :
      Measurable fun u : (ℝ × X) × (ℝ × X) => (u, ()))
  simp only [Function.comp_def, Kernel.const_apply] at h
  exact h

variable (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)

/-! ### Pathwise identities -/

lemma exp_split (c a b t : ℝ) : ENNReal.ofReal (Real.exp (-(c * (t - a))))
    = ENNReal.ofReal (Real.exp (-(c * (t - b)))) * ENNReal.ofReal (Real.exp (-(c * (b - a)))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- The mild form of the solution: decomposition at the last atom of the chain. -/
lemma sol_eq_mild (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (c : ℝ) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) :
    sol ρ w t₀ g c m q = ENNReal.ofReal (Real.exp (-(c * (q.1 - t₀)))) * g q
      + ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
          * sol ρ w t₀ g c m (p.1, p.2.1)) ∂m := by
  have hm : Measurable fun p : Atom X =>
      link ρ w t₀ q p * ∑' n, chain ρ w t₀ g m n (p.1, p.2.1) :=
    ((measurable_link ρ w t₀ hρ hw).comp (measurable_const.prodMk measurable_id)).mul
      ((Measurable.tsum fun n => measurable_chain ρ w t₀ g hρ hw hg m n).comp
        (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
  unfold sol
  rw [tsum_chain_eq ρ w t₀ g hρ hw hg m q, mul_add, ← lintegral_const_mul _ hm]
  congr 1
  refine lintegral_congr fun p => ?_
  rw [exp_split c t₀ p.1 q.1]
  ring

lemma sol_eq_iSup_solN (c : ℝ) (m : Measure (Atom X)) (q : ℝ × X) :
    sol ρ w t₀ g c m q = ⨆ n, solN ρ w t₀ g c n m q := by
  unfold sol solN
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]

lemma solN_mono (c : ℝ) (m : Measure (Atom X)) (q : ℝ × X) :
    Monotone fun n => solN ρ w t₀ g c n m q := by
  intro n k hnk
  unfold solN
  exact mul_le_mul' le_rfl
    (Finset.sum_le_sum_of_subset (Finset.range_mono hnk))

/-- The term without atoms of the kernel. -/
lemma le_solK (c : ℝ) (m : Measure (Atom X)) (a q : ℝ × X) :
    ENNReal.ofReal (Real.exp (-(c * (q.1 - a.1)))) * ρ (q.1 - a.1) q.2 a.2 ≤ solK ρ w c m a q := by
  unfold solK sol
  have h : chain ρ w a.1 (kprof ρ a.1 a.2) m 0 q
      ≤ ∑' n, chain ρ w a.1 (kprof ρ a.1 a.2) m n q :=
    le_tsum (fun n => chain ρ w a.1 (kprof ρ a.1 a.2) m n q) 0
  exact mul_le_mul' le_rfl h

variable {lam : Measure X} {ν : Measure ℝ}

/-- Integration against the intensity `ds lam(dy) ν(dz)` of a function of the form
`1_{t₀ < s < T} w(z) G(s, y)`. -/
lemma lintegral_intensity [SFinite lam] [SFinite ν] (hw : Measurable w) {G : ℝ × X → ℝ≥0∞}
    (hG : Measurable G) (T : ℝ) :
    ∫⁻ p : Atom X, (if t₀ < p.1 ∧ p.1 < T then w p.2.2 * G (p.1, p.2.1) else 0)
        ∂((volume : Measure ℝ).prod (lam.prod ν))
      = (∫⁻ z, w z ∂ν) * ∫⁻ s in Ioo t₀ T, ∫⁻ y, G (s, y) ∂lam := by
  have hmeas : Measurable fun p : Atom X =>
      if t₀ < p.1 ∧ p.1 < T then w p.2.2 * G (p.1, p.2.1) else 0 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    · exact (hw.comp (by fun_prop : Measurable fun p : Atom X => p.2.2)).mul
        (hG.comp (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have key : ∀ s, ∫⁻ yz : X × ℝ, (if t₀ < s ∧ s < T then w yz.2 * G (s, yz.1) else 0)
        ∂(lam.prod ν)
      = (Ioo t₀ T).indicator (fun s => (∫⁻ z, w z ∂ν) * ∫⁻ y, G (s, y) ∂lam) s := by
    intro s
    by_cases hs : t₀ < s ∧ s < T
    · simp only [hs, and_self, ↓reduceIte]
      have hGs : Measurable fun y : X => G (s, y) :=
        hG.comp (by fun_prop : Measurable fun y : X => (s, y))
      have e : ∀ yz : X × ℝ, w yz.2 * G (s, yz.1) = G (s, yz.1) * w yz.2 := fun yz =>
        mul_comm _ _
      simp_rw [e]
      rw [indicator_of_mem (show s ∈ Ioo t₀ T from hs),
        lintegral_prod_mul hGs.aemeasurable hw.aemeasurable, mul_comm]
    · simp only [hs, ↓reduceIte, lintegral_zero]
      rw [indicator_of_notMem (show s ∉ Ioo t₀ T from hs)]
  simp_rw [key]
  have hI : Measurable fun s : ℝ => ∫⁻ y, G (s, y) ∂lam := hG.lintegral_prod_right'
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hI]

/-- **Composition.** `∫ Z_m((s,y); q) u_m(s,y) dy ≤ u_m(q)` for `t₀ < s < q.1`. -/
theorem lintegral_solK_mul_sol_le [SFinite lam] (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (c : ℝ) (m : Measure (Atom X)) [SFinite m]
    {s : ℝ} (hs : t₀ < s) (q : ℝ × X) (hsq : s < q.1) :
    ∫⁻ y, solK ρ w c m (s, y) q * sol ρ w t₀ g c m (s, y) ∂lam ≤ sol ρ w t₀ g c m q := by
  have hu : Measurable (sol ρ w t₀ g c m) :=
    measurable_sol ρ w t₀ g hρ.measurable hw hg.measurable c m
  have husy : Measurable fun y : X => sol ρ w t₀ g c m (s, y) :=
    hu.comp (by fun_prop : Measurable fun y : X => (s, y))
  have hup : Measurable fun p : Atom X => sol ρ w t₀ g c m (p.1, p.2.1) :=
    hu.comp (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))
  have hNK : ∀ n, Measurable fun u : X × (ℝ × X) => solN ρ w s (kprof ρ s u.1) c n m u.2 :=
    fun n => by
      have h := (measurable_solNK ρ w hρ.measurable hw c n m).comp
        (by fun_prop : Measurable fun u : X × (ℝ × X) => ((s, u.1), u.2))
      exact h
  have key : ∀ n (q : ℝ × X), s < q.1 →
      ∫⁻ y, solN ρ w s (kprof ρ s y) c n m q * sol ρ w t₀ g c m (s, y) ∂lam
        ≤ sol ρ w t₀ g c m q := by
    intro n
    induction n with
    | zero =>
      intro q _
      simp [solN]
    | succ n ih =>
      intro q hsq
      have hlk : Measurable fun p : Atom X => link ρ w s q p := by
        have h := (measurable_link ρ w s hρ.measurable hw).comp
          (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q, p))
        exact h
      have hlk0 : Measurable fun p : Atom X => link ρ w t₀ q p := by
        have h := (measurable_link ρ w t₀ hρ.measurable hw).comp
          (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q, p))
        exact h
      have hE : Measurable fun p : Atom X =>
          ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1)))) := by fun_prop
      have hE' : Measurable fun p : Atom X =>
          ENNReal.ofReal (Real.exp (-(c * (s - p.1)))) := by fun_prop
      have hρy : Measurable fun y : X => ρ (q.1 - s) q.2 y := by
        have h := hρ.measurable.comp (by fun_prop : Measurable fun y : X => (q.1 - s, q.2, y))
        exact h
      have hρu : Measurable fun y : X => ρ (q.1 - s) q.2 y * sol ρ w t₀ g c m (s, y) :=
        hρy.mul husy
      have hL0 : Measurable fun p : Atom X =>
          if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0 := by
        refine Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_const)
        · have h1 := hρ.measurable.comp
            (by fun_prop : Measurable fun p : Atom X => (q.1 - p.1, q.2, p.2.1))
          have h2 := hw.comp (by fun_prop : Measurable fun p : Atom X => p.2.2)
          exact h2.mul h1
      -- expansion of the kernel at its last atom
      have e1 : ∀ y, solN ρ w s (kprof ρ s y) c (n + 1) m q * sol ρ w t₀ g c m (s, y)
          = ENNReal.ofReal (Real.exp (-(c * (q.1 - s))))
              * (ρ (q.1 - s) q.2 y * sol ρ w t₀ g c m (s, y))
            + ∫⁻ p, link ρ w s q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
                * solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)) * sol ρ w t₀ g c m (s, y) ∂m := by
        intro y
        have hmp : Measurable fun p : Atom X => link ρ w s q p
            * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)) := by
          have h3 := (hNK n).comp
            (by fun_prop : Measurable fun p : Atom X => (y, (p.1, p.2.1)))
          exact hlk.mul (hE.mul h3)
        rw [solN_succ ρ w s (kprof ρ s y) hρ.measurable hw (measurable_kprof ρ hρ.measurable s y)
          c m n q, add_mul, lintegral_mul_const _ hmp]
        have hkq : kprof ρ s y q = ρ (q.1 - s) q.2 y := rfl
        rw [hkq]
        ring
      have hJ : Measurable fun z : X × Atom X => link ρ w s q z.2
          * (ENNReal.ofReal (Real.exp (-(c * (q.1 - z.2.1))))
            * solN ρ w s (kprof ρ s z.1) c n m (z.2.1, z.2.2.1)) * sol ρ w t₀ g c m (s, z.1) := by
        have h1 := hlk.comp (measurable_snd : Measurable fun z : X × Atom X => z.2)
        have h2 := hE.comp (measurable_snd : Measurable fun z : X × Atom X => z.2)
        have h3 := (hNK n).comp
          (by fun_prop : Measurable fun z : X × Atom X => (z.1, (z.2.1, z.2.2.1)))
        have h4 := husy.comp (measurable_fst : Measurable fun z : X × Atom X => z.1)
        exact (h1.mul (h2.mul h3)).mul h4
      have hsw : ∫⁻ y, ∫⁻ p, link ρ w s q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
            * solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)) * sol ρ w t₀ g c m (s, y) ∂m ∂lam
          = ∫⁻ p, ∫⁻ y, link ρ w s q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
            * solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)) * sol ρ w t₀ g c m (s, y) ∂lam ∂m :=
        lintegral_lintegral_swap hJ.aemeasurable
      have hin : ∀ p : Atom X, ∫⁻ y, link ρ w s q p
            * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)) * sol ρ w t₀ g c m (s, y) ∂lam
          ≤ link ρ w s q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * sol ρ w t₀ g c m (p.1, p.2.1)) := by
        intro p
        have hmy : Measurable fun y : X => solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)
            * sol ρ w t₀ g c m (s, y) := by
          have h3 := (hNK n).comp (by fun_prop : Measurable fun y : X => (y, (p.1, p.2.1)))
          exact h3.mul husy
        have e : ∀ y, link ρ w s q p * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1)) * sol ρ w t₀ g c m (s, y)
            = link ρ w s q p * ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * (solN ρ w s (kprof ρ s y) c n m (p.1, p.2.1) * sol ρ w t₀ g c m (s, y)) :=
          fun y => by ring
        simp_rw [e]
        rw [lintegral_const_mul _ hmy, mul_assoc]
        by_cases hp : s < p.1 ∧ p.1 < q.1
        · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ih (p.1, p.2.1) hp.1))
        · rw [show link ρ w s q p = 0 from ite_eq_right hp]
          simp
      -- the term without atoms of the kernel
      have hA : ∫⁻ y, ρ (q.1 - s) q.2 y * sol ρ w t₀ g c m (s, y) ∂lam
          = ENNReal.ofReal (Real.exp (-(c * (s - t₀)))) * g q
            + ∫⁻ p, (if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0)
                * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
                  * sol ρ w t₀ g c m (p.1, p.2.1)) ∂m := by
        have e2 : ∀ y, ρ (q.1 - s) q.2 y * sol ρ w t₀ g c m (s, y)
            = ENNReal.ofReal (Real.exp (-(c * (s - t₀)))) * (ρ (q.1 - s) q.2 y * g (s, y))
              + ∫⁻ p, ρ (q.1 - s) q.2 y * link ρ w t₀ (s, y) p
                  * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
                    * sol ρ w t₀ g c m (p.1, p.2.1)) ∂m := by
          intro y
          have hmp : Measurable fun p : Atom X => link ρ w t₀ (s, y) p
              * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
                * sol ρ w t₀ g c m (p.1, p.2.1)) := by
            have h1 := (measurable_link ρ w t₀ hρ.measurable hw).comp
              (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => ((s, y), p))
            exact h1.mul (hE'.mul hup)
          rw [sol_eq_mild ρ w t₀ g hρ.measurable hw hg.measurable c m (s, y)]
          dsimp only
          rw [mul_add, ← lintegral_const_mul _ hmp]
          congr 1
          · ring
          · refine lintegral_congr fun p => ?_
            ring
        have hρg : Measurable fun y : X => ρ (q.1 - s) q.2 y * g (s, y) :=
          hρy.mul (hg.measurable.comp (by fun_prop : Measurable fun y : X => (s, y)))
        have hJ2 : Measurable fun z : X × Atom X => ρ (q.1 - s) q.2 z.1 * link ρ w t₀ (s, z.1) z.2
            * (ENNReal.ofReal (Real.exp (-(c * (s - z.2.1))))
              * sol ρ w t₀ g c m (z.2.1, z.2.2.1)) := by
          have h1 := hρy.comp (measurable_fst : Measurable fun z : X × Atom X => z.1)
          have h2 := (measurable_link ρ w t₀ hρ.measurable hw).comp
            (by fun_prop : Measurable fun z : X × Atom X => ((s, z.1), z.2))
          have h3 := (hE'.mul hup).comp (measurable_snd : Measurable fun z : X × Atom X => z.2)
          exact (h1.mul h2).mul h3
        have hsw2 : ∫⁻ y, ∫⁻ p, ρ (q.1 - s) q.2 y * link ρ w t₀ (s, y) p
              * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
                * sol ρ w t₀ g c m (p.1, p.2.1)) ∂m ∂lam
            = ∫⁻ p, ∫⁻ y, ρ (q.1 - s) q.2 y * link ρ w t₀ (s, y) p
              * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
                * sol ρ w t₀ g c m (p.1, p.2.1)) ∂lam ∂m :=
          lintegral_lintegral_swap hJ2.aemeasurable
        simp_rw [e2]
        rw [lintegral_add_left (hρg.const_mul _), lintegral_const_mul _ hρg,
          hg.lintegral_eq s q.1 q.2 hs hsq, hsw2]
        congr 1
        refine lintegral_congr fun p => ?_
        have hmy : Measurable fun y : X => ρ (q.1 - s) q.2 y * link ρ w t₀ (s, y) p := by
          have h2 := (measurable_link ρ w t₀ hρ.measurable hw).comp
            (by fun_prop : Measurable fun y : X => ((s, y), p))
          exact hρy.mul h2
        have hl := lintegral_rho_mul_link ρ w t₀ hρ hsq q.2 p.1 p.2.1 p.2.2
        rw [lintegral_mul_const _ hmy]
        exact congrArg (· * _) hl
      simp_rw [e1]
      rw [lintegral_add_left (hρu.const_mul _), lintegral_const_mul _ hρu, hsw, hA]
      refine (add_le_add le_rfl (lintegral_mono hin)).trans ?_
      conv_rhs => rw [sol_eq_mild ρ w t₀ g hρ.measurable hw hg.measurable c m q]
      have hm1 : Measurable fun p : Atom X =>
          (if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0)
            * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
              * sol ρ w t₀ g c m (p.1, p.2.1)) := hL0.mul (hE'.mul hup)
      have hm2 : Measurable fun p : Atom X =>
          (if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0)
            * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * sol ρ w t₀ g c m (p.1, p.2.1)) := hL0.mul (hE.mul hup)
      rw [mul_add, ← mul_assoc, ← exp_split c t₀ s q.1, ← lintegral_const_mul _ hm1, add_assoc]
      refine add_le_add le_rfl ?_
      have e3 : ∀ p : Atom X, ENNReal.ofReal (Real.exp (-(c * (q.1 - s))))
            * ((if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0)
              * (ENNReal.ofReal (Real.exp (-(c * (s - p.1))))
                * sol ρ w t₀ g c m (p.1, p.2.1)))
          = (if t₀ < p.1 ∧ p.1 < s then w p.2.2 * ρ (q.1 - p.1) q.2 p.2.1 else 0)
            * (ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1))))
              * sol ρ w t₀ g c m (p.1, p.2.1)) := by
        intro p
        rw [exp_split c p.1 s q.1]
        ring
      simp_rw [e3]
      rw [← lintegral_add_left hm2]
      refine lintegral_mono fun p => ?_
      rw [← add_mul]
      refine mul_le_mul' ?_ le_rfl
      unfold link
      by_cases h1 : t₀ < p.1 ∧ p.1 < s
      · rw [ite_eq_left h1, ite_eq_right (fun h : s < p.1 ∧ p.1 < q.1 => lt_asymm h1.2 h.1),
          ite_eq_left (⟨h1.1, h1.2.trans hsq⟩ : t₀ < p.1 ∧ p.1 < q.1), add_zero]
      · by_cases h2 : s < p.1 ∧ p.1 < q.1
        · rw [ite_eq_right h1, ite_eq_left h2,
            ite_eq_left (⟨hs.trans h2.1, h2.2⟩ : t₀ < p.1 ∧ p.1 < q.1), zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, zero_add]
          exact zero_le
  have e : ∀ y, solK ρ w c m (s, y) q * sol ρ w t₀ g c m (s, y)
      = ⨆ n, solN ρ w s (kprof ρ s y) c n m q * sol ρ w t₀ g c m (s, y) := by
    intro y
    show sol ρ w s (kprof ρ s y) c m q * _ = _
    rw [sol_eq_iSup_solN, ENNReal.iSup_mul]
  simp_rw [e]
  have hmn : ∀ n, Measurable fun y : X =>
      solN ρ w s (kprof ρ s y) c n m q * sol ρ w t₀ g c m (s, y) := fun n => by
    have h3 := (hNK n).comp (by fun_prop : Measurable fun y : X => (y, q))
    exact h3.mul husy
  rw [lintegral_iSup hmn (fun n k hnk y => mul_le_mul' (solN_mono ρ w s _ c m q hnk) le_rfl)]
  exact iSup_le fun n => key n q hsq

/-! ### Expansion at the last atom of the second configuration -/

/-- `linkL cs cl m q (s,y,z) = 1_{t₀<s<q.1} w(z) e^{-cl (q.1 - s)} Z_m((s,y); q)`. -/
noncomputable def linkL (cs cl : ℝ) (m : Measure (Atom X)) (q : ℝ × X) (p : Atom X) : ℝ≥0∞ :=
  if t₀ < p.1 ∧ p.1 < q.1 then
    w p.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1)))) * solK ρ w cs m (p.1, p.2.1) q)
  else 0

lemma measurable_linkL (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (cs cl : ℝ) (m : Measure (Atom X)) [SFinite m] :
    Measurable fun u : (ℝ × X) × Atom X => linkL ρ w t₀ cs cl m u.1 u.2 := by
  unfold linkL
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  · have h1 := (measurable_solK ρ w hρ hw cs m).comp
      (by fun_prop : Measurable fun u : (ℝ × X) × Atom X => ((u.2.1, u.2.2.1), u.1))
    have h2 : Measurable fun u : (ℝ × X) × Atom X =>
        ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - u.2.1)))) := by fun_prop
    have h3 := hw.comp (by fun_prop : Measurable fun u : (ℝ × X) × Atom X => u.2.2.2)
    exact h3.mul (h2.mul h1)

/-- The part of `sol (cs + cl) (m + m')` with fewer than `K` atoms of `m'`, written by
decomposition at the last atom of `m'`. -/
noncomputable def solL (cs cl : ℝ) (m m' : Measure (Atom X)) : ℕ → ℝ × X → ℝ≥0∞
  | 0 => fun _ => 0
  | K + 1 => fun q => ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q
      + ∫⁻ p, linkL ρ w t₀ cs cl m q p * solL cs cl m m' K (p.1, p.2.1) ∂m'

lemma measurable_solL_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) (m : Measure (Atom X)) [SFinite m]
    (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] (K : ℕ) :
    Measurable fun u : (ℝ × X) × Ω => solL ρ w t₀ g cs cl m (N u.2) K u.1 := by
  induction K with
  | zero =>
    simp only [solL]
    exact measurable_const
  | succ K ih =>
    have hf : Measurable fun v : ((ℝ × X) × Ω) × Atom X => linkL ρ w t₀ cs cl m v.1.1 v.2
        * solL ρ w t₀ g cs cl m (N v.1.2) K (v.2.1, v.2.2.1) := by
      have h1 := (measurable_linkL ρ w t₀ hρ hw cs cl m).comp
        (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => (v.1.1, v.2))
      have h2 := ih.comp
        (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => ((v.2.1, v.2.2.1), v.1.2))
      exact h1.mul h2
    have h3 := Measurable.lintegral_kernel_prod_right' (κ := N.comap Prod.snd measurable_snd) hf
    have h4 : Measurable fun u : (ℝ × X) × Ω =>
        ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - t₀)))) * sol ρ w t₀ g cs m u.1 :=
      (by fun_prop : Measurable fun u : (ℝ × X) × Ω =>
        ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - t₀))))).mul
        ((measurable_sol ρ w t₀ g hρ hw hg cs m).comp measurable_fst)
    have h3' : Measurable fun u : (ℝ × X) × Ω => ∫⁻ p, linkL ρ w t₀ cs cl m u.1 p
        * solL ρ w t₀ g cs cl m (N u.2) K (p.1, p.2.1) ∂(N u.2) := by
      simpa only [Kernel.comap_apply] using h3
    have e : (fun u : (ℝ × X) × Ω => solL ρ w t₀ g cs cl m (N u.2) (K + 1) u.1)
        = fun u => ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - t₀)))) * sol ρ w t₀ g cs m u.1
          + ∫⁻ p, linkL ρ w t₀ cs cl m u.1 p
            * solL ρ w t₀ g cs cl m (N u.2) K (p.1, p.2.1) ∂(N u.2) := rfl
    rw [e]
    exact h4.add h3'

lemma measurable_solL (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) (m m' : Measure (Atom X)) [SFinite m]
    [SFinite m'] (K : ℕ) : Measurable (solL ρ w t₀ g cs cl m m' K) := by
  have h := (measurable_solL_kernel ρ w t₀ g hρ hw hg cs cl m (Kernel.const Unit m') K).comp
    (measurable_id.prodMk measurable_const : Measurable fun q : ℝ × X => (q, ()))
  simp only [Function.comp_def, Kernel.const_apply] at h
  exact h

lemma solL_add_dirac [MeasurableSingletonClass X] (cs cl : ℝ) (m m' : Measure (Atom X))
    (p₀ : Atom X) (K : ℕ) (q : ℝ × X) (h : q.1 ≤ p₀.1) :
    solL ρ w t₀ g cs cl m (m' + Measure.dirac p₀) K q = solL ρ w t₀ g cs cl m m' K q := by
  induction K generalizing q with
  | zero => rfl
  | succ K ih =>
    simp only [solL]
    rw [lintegral_add_measure, lintegral_dirac]
    have h0 : linkL ρ w t₀ cs cl m q p₀ = 0 := ite_eq_right fun hc => (not_lt.mpr h) hc.2
    rw [h0, zero_mul, add_zero]
    congr 1
    refine lintegral_congr fun p => ?_
    by_cases hp : t₀ < p.1 ∧ p.1 < q.1
    · rw [ih (p.1, p.2.1) (hp.2.le.trans h)]
    · rw [show linkL ρ w t₀ cs cl m q p = 0 from ite_eq_right hp, zero_mul, zero_mul]

lemma solL_le_succ (cs cl : ℝ) (m m' : Measure (Atom X)) (K : ℕ) (q : ℝ × X) :
    solL ρ w t₀ g cs cl m m' K q ≤ solL ρ w t₀ g cs cl m m' (K + 1) q := by
  induction K generalizing q with
  | zero =>
    simp only [solL]
    exact zero_le
  | succ K ih =>
    have e : ∀ (J : ℕ) (q : ℝ × X), solL ρ w t₀ g cs cl m m' (J + 1) q
        = ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q
          + ∫⁻ p, linkL ρ w t₀ cs cl m q p * solL ρ w t₀ g cs cl m m' J (p.1, p.2.1) ∂m' :=
      fun J q => rfl
    rw [e K q, e (K + 1) q]
    exact add_le_add le_rfl (lintegral_mono fun p => mul_le_mul' le_rfl (ih _))

lemma exp_add_split (c₁ c₂ t : ℝ) : ENNReal.ofReal (Real.exp (-((c₁ + c₂) * t)))
    = ENNReal.ofReal (Real.exp (-(c₂ * t))) * ENNReal.ofReal (Real.exp (-(c₁ * t))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- The chains of `m + m'` with fewer than `n` atoms are dominated by `solL n`. -/
theorem solN_add_le_solL (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) (m m' : Measure (Atom X)) [SFinite m]
    [SFinite m'] (n : ℕ) (q : ℝ × X) :
    solN ρ w t₀ g (cs + cl) n (m + m') q ≤ solL ρ w t₀ g cs cl m m' n q := by
  induction n generalizing q with
  | zero => simp [solN]
  | succ n ih =>
    have eL : ∀ (J : ℕ) (q : ℝ × X), solL ρ w t₀ g cs cl m m' (J + 1) q
        = ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q
          + ∫⁻ p, linkL ρ w t₀ cs cl m q p * solL ρ w t₀ g cs cl m m' J (p.1, p.2.1) ∂m' :=
      fun J q => rfl
    have h0 : ENNReal.ofReal (Real.exp (-(cs * (q.1 - t₀)))) * g q ≤ sol ρ w t₀ g cs m q := by
      unfold sol
      exact mul_le_mul' le_rfl (le_tsum (fun n => chain ρ w t₀ g m n q) 0)
    rw [solN_succ ρ w t₀ g hρ hw hg (cs + cl) (m + m') n q, lintegral_add_measure]
    have hb1 : ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
          * solN ρ w t₀ g (cs + cl) n (m + m') (p.1, p.2.1)) ∂m
        ≤ ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
          * solL ρ w t₀ g cs cl m m' n (p.1, p.2.1)) ∂m :=
      lintegral_mono fun p => mul_le_mul' le_rfl (mul_le_mul' le_rfl (ih _))
    have hb2 : ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
          * solN ρ w t₀ g (cs + cl) n (m + m') (p.1, p.2.1)) ∂m'
        ≤ ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
          * solL ρ w t₀ g cs cl m m' n (p.1, p.2.1)) ∂m' :=
      lintegral_mono fun p => mul_le_mul' le_rfl (mul_le_mul' le_rfl (ih _))
    refine (add_le_add le_rfl (add_le_add hb1 hb2)).trans ?_
    cases n with
    | zero =>
      simp only [solL, mul_zero, lintegral_zero, add_zero]
      rw [exp_add_split cs cl, mul_assoc]
      exact mul_le_mul' le_rfl h0
    | succ k =>
      have hu : Measurable (sol ρ w t₀ g cs m) := measurable_sol ρ w t₀ g hρ hw hg cs m
      have hup : Measurable fun p : Atom X => sol ρ w t₀ g cs m (p.1, p.2.1) :=
        hu.comp (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))
      have hlk : Measurable fun p : Atom X => link ρ w t₀ q p := by
        have h := (measurable_link ρ w t₀ hρ hw).comp
          (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q, p))
        exact h
      have hE1 : Measurable fun p : Atom X =>
          ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1)))) := by fun_prop
      have hE2 : Measurable fun p : Atom X =>
          ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1)))) := by fun_prop
      have hLp : ∀ j, Measurable fun p : Atom X =>
          solL ρ w t₀ g cs cl m m' j (p.1, p.2.1) := fun j =>
        (measurable_solL ρ w t₀ g hρ hw hg cs cl m m' j).comp
          (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1))
      have hlinkL := measurable_linkL ρ w t₀ hρ hw cs cl m
      have hZ := measurable_solK ρ w hρ hw cs m
      -- (1) expansion of `solL (k+1)` inside the integral against `m`
      have e1 : ∀ p : Atom X, link ρ w t₀ q p
            * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
              * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1))
          = ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
              * (link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                * sol ρ w t₀ g cs m (p.1, p.2.1)))
            + ∫⁻ p'', link ρ w t₀ q p * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
                * linkL ρ w t₀ cs cl m (p.1, p.2.1) p''
                * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) ∂m' := by
        intro p
        have hmp : Measurable fun p'' : Atom X => linkL ρ w t₀ cs cl m (p.1, p.2.1) p''
            * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) := by
          have h1 := hlinkL.comp (measurable_const.prodMk measurable_id :
            Measurable fun p'' : Atom X => ((p.1, p.2.1), p''))
          exact h1.mul (hLp k)
        rw [eL k (p.1, p.2.1)]
        dsimp only
        rw [mul_add, mul_add, ← lintegral_const_mul _ hmp, ← lintegral_const_mul _ (hmp.const_mul _)]
        congr 1
        · rw [exp_add_split cs cl, exp_split cl t₀ p.1 q.1]
          ring
        · refine lintegral_congr fun p'' => ?_
          ring
      have hmA : Measurable fun p : Atom X => link ρ w t₀ q p
          * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1)))) * sol ρ w t₀ g cs m (p.1, p.2.1)) :=
        hlk.mul (hE2.mul hup)
      have hJ : Measurable fun z : Atom X × Atom X => link ρ w t₀ q z.1
          * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - z.1.1))))
          * linkL ρ w t₀ cs cl m (z.1.1, z.1.2.1) z.2
          * solL ρ w t₀ g cs cl m m' k (z.2.1, z.2.2.1) := by
        have h1 := hlk.comp (measurable_fst : Measurable fun z : Atom X × Atom X => z.1)
        have h1' := hE1.comp (measurable_fst : Measurable fun z : Atom X × Atom X => z.1)
        have h2 := hlinkL.comp
          (by fun_prop : Measurable fun z : Atom X × Atom X => ((z.1.1, z.1.2.1), z.2))
        have h3 := (hLp k).comp (measurable_snd : Measurable fun z : Atom X × Atom X => z.2)
        exact ((h1.mul h1').mul h2).mul h3
      have hsw : ∫⁻ p, ∫⁻ p'', link ρ w t₀ q p
            * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
            * linkL ρ w t₀ cs cl m (p.1, p.2.1) p''
            * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) ∂m' ∂m
          = ∫⁻ p'', ∫⁻ p, link ρ w t₀ q p
            * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
            * linkL ρ w t₀ cs cl m (p.1, p.2.1) p''
            * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) ∂m ∂m' :=
        lintegral_lintegral_swap hJ.aemeasurable
      -- (2) the inner integral against `m`
      have hin : ∀ p'' : Atom X, ∫⁻ p, link ρ w t₀ q p
            * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
            * linkL ρ w t₀ cs cl m (p.1, p.2.1) p''
            * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) ∂m
          = (if t₀ < p''.1 ∧ p''.1 < q.1 then
              w p''.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p''.1))))
                * ∫⁻ p, link ρ w p''.1 q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                    * solK ρ w cs m (p''.1, p''.2.1) (p.1, p.2.1)) ∂m)
            else 0) * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) := by
        intro p''
        have hmp : Measurable fun p : Atom X => link ρ w t₀ q p
            * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
            * linkL ρ w t₀ cs cl m (p.1, p.2.1) p'' := by
          have h2 := hlinkL.comp
            (by fun_prop : Measurable fun p : Atom X => ((p.1, p.2.1), p''))
          exact (hlk.mul hE1).mul h2
        have hmK : Measurable fun p : Atom X => link ρ w p''.1 q p
            * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
              * solK ρ w cs m (p''.1, p''.2.1) (p.1, p.2.1)) := by
          have h1 := (measurable_link ρ w p''.1 hρ hw).comp
            (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (q, p))
          have h2 := hZ.comp
            (by fun_prop : Measurable fun p : Atom X => ((p''.1, p''.2.1), (p.1, p.2.1)))
          exact h1.mul (hE2.mul h2)
        rw [lintegral_mul_const _ hmp]
        congr 1
        by_cases hc : t₀ < p''.1 ∧ p''.1 < q.1
        · rw [ite_eq_left hc, ← lintegral_const_mul _ hmK,
            ← lintegral_const_mul _ (hmK.const_mul _)]
          refine lintegral_congr fun p => ?_
          unfold link linkL
          dsimp only
          by_cases h1 : t₀ < p.1 ∧ p.1 < q.1
          · by_cases h2 : p''.1 < p.1
            · rw [ite_eq_left h1, ite_eq_left (⟨hc.1, h2⟩ : t₀ < p''.1 ∧ p''.1 < p.1),
                ite_eq_left (⟨h2, h1.2⟩ : p''.1 < p.1 ∧ p.1 < q.1), exp_add_split cs cl,
                exp_split cl p''.1 p.1 q.1]
              ring
            · rw [ite_eq_right (fun h : t₀ < p''.1 ∧ p''.1 < p.1 => h2 h.2),
                ite_eq_right (fun h : p''.1 < p.1 ∧ p.1 < q.1 => h2 h.1)]
              simp
          · rw [ite_eq_right h1,
              ite_eq_right (fun h : p''.1 < p.1 ∧ p.1 < q.1 => h1 ⟨hc.1.trans h.1, h.2⟩)]
            simp
        · rw [ite_eq_right hc]
          have hz : ∀ p : Atom X, link ρ w t₀ q p
              * ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
              * linkL ρ w t₀ cs cl m (p.1, p.2.1) p'' = 0 := by
            intro p
            unfold link linkL
            dsimp only
            by_cases h1 : t₀ < p.1 ∧ p.1 < q.1
            · rw [ite_eq_right
                (fun h : t₀ < p''.1 ∧ p''.1 < p.1 => hc ⟨h.1, h.2.trans h1.2⟩)]
              simp
            · rw [ite_eq_right h1]
              simp
          simp [hz]
      -- (3) the integral against `m`
      have hIm : ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
            * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1)) ∂m
          = ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
              * ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                * sol ρ w t₀ g cs m (p.1, p.2.1)) ∂m
            + ∫⁻ p'', (if t₀ < p''.1 ∧ p''.1 < q.1 then
                w p''.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p''.1))))
                  * ∫⁻ p, link ρ w p''.1 q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                      * solK ρ w cs m (p''.1, p''.2.1) (p.1, p.2.1)) ∂m)
              else 0) * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) ∂m' := by
        rw [lintegral_congr e1, lintegral_add_left (hmA.const_mul _), lintegral_const_mul _ hmA,
          hsw, lintegral_congr hin]
      -- (4) the integral against `m'`
      have hIm' : ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - p.1))))
            * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1)) ∂m'
          = ∫⁻ p, (if t₀ < p.1 ∧ p.1 < q.1 then
                w p.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1))))
                  * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1)))) * ρ (q.1 - p.1) q.2 p.2.1))
              else 0) * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1) ∂m' := by
        refine lintegral_congr fun p => ?_
        unfold link
        by_cases hc : t₀ < p.1 ∧ p.1 < q.1
        · rw [ite_eq_left hc, ite_eq_left hc, exp_add_split cs cl]
          ring
        · rw [ite_eq_right hc, ite_eq_right hc]
          simp
      have hD : Measurable fun p : Atom X => (if t₀ < p.1 ∧ p.1 < q.1 then
            w p.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1))))
              * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1)))) * ρ (q.1 - p.1) q.2 p.2.1))
          else 0) * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1) := by
        refine Measurable.mul (Measurable.ite ?_ ?_ measurable_const) (hLp (k + 1))
        · exact (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_const)
        · have h1 := hρ.comp (by fun_prop : Measurable fun p : Atom X => (q.1 - p.1, q.2, p.2.1))
          have h2 := hw.comp (by fun_prop : Measurable fun p : Atom X => p.2.2)
          have h3 : Measurable fun p : Atom X =>
              ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1)))) := by fun_prop
          exact h2.mul (h3.mul (hE2.mul h1))
      -- (5) the two integrals against `m'` together
      have hCD : ∀ p'' : Atom X,
          (if t₀ < p''.1 ∧ p''.1 < q.1 then
              w p''.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p''.1))))
                * ∫⁻ p, link ρ w p''.1 q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                    * solK ρ w cs m (p''.1, p''.2.1) (p.1, p.2.1)) ∂m)
            else 0) * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1)
          + (if t₀ < p''.1 ∧ p''.1 < q.1 then
                w p''.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p''.1))))
                  * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p''.1))))
                    * ρ (q.1 - p''.1) q.2 p''.2.1))
              else 0) * solL ρ w t₀ g cs cl m m' (k + 1) (p''.1, p''.2.1)
          ≤ linkL ρ w t₀ cs cl m q p'' * solL ρ w t₀ g cs cl m m' (k + 1) (p''.1, p''.2.1) := by
        intro p''
        refine (add_le_add (mul_le_mul' le_rfl (solL_le_succ ρ w t₀ g cs cl m m' k _))
          le_rfl).trans (le_of_eq ?_)
        rw [← add_mul]
        congr 1
        unfold linkL
        by_cases hc : t₀ < p''.1 ∧ p''.1 < q.1
        · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
          have hK : solK ρ w cs m (p''.1, p''.2.1) q
              = ENNReal.ofReal (Real.exp (-(cs * (q.1 - p''.1)))) * ρ (q.1 - p''.1) q.2 p''.2.1
                + ∫⁻ p, link ρ w p''.1 q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                    * solK ρ w cs m (p''.1, p''.2.1) (p.1, p.2.1)) ∂m :=
            sol_eq_mild ρ w p''.1 (kprof ρ p''.1 p''.2.1) hρ hw
              (measurable_kprof ρ hρ p''.1 p''.2.1) cs m q
          rw [hK]
          ring
        · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]
      rw [hIm, hIm', eL (k + 1) q]
      have hX : ∫⁻ p'', (if t₀ < p''.1 ∧ p''.1 < q.1 then
                w p''.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p''.1))))
                  * ∫⁻ p, link ρ w p''.1 q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                      * solK ρ w cs m (p''.1, p''.2.1) (p.1, p.2.1)) ∂m)
              else 0) * solL ρ w t₀ g cs cl m m' k (p''.1, p''.2.1) ∂m'
            + ∫⁻ p, (if t₀ < p.1 ∧ p.1 < q.1 then
                w p.2.2 * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1))))
                  * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1)))) * ρ (q.1 - p.1) q.2 p.2.1))
              else 0) * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1) ∂m'
          ≤ ∫⁻ p, linkL ρ w t₀ cs cl m q p
              * solL ρ w t₀ g cs cl m m' (k + 1) (p.1, p.2.1) ∂m' := by
        rw [← lintegral_add_right _ hD]
        exact lintegral_mono hCD
      have hu' : ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q
          = ENNReal.ofReal (Real.exp (-((cs + cl) * (q.1 - t₀)))) * g q
            + ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
              * ∫⁻ p, link ρ w t₀ q p * (ENNReal.ofReal (Real.exp (-(cs * (q.1 - p.1))))
                * sol ρ w t₀ g cs m (p.1, p.2.1)) ∂m := by
        conv_lhs => rw [sol_eq_mild ρ w t₀ g hρ hw hg cs m q]
        rw [mul_add, ← mul_assoc, ← exp_add_split cs cl]
      rw [hu']
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl hX)
      ring

/-- Expansion of `sol (cs + cl) (m + m')` at the last atom of `m'`. -/
theorem sol_add_le_iSup_solL (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) (m m' : Measure (Atom X)) [SFinite m]
    [SFinite m'] (q : ℝ × X) :
    sol ρ w t₀ g (cs + cl) (m + m') q ≤ ⨆ K, solL ρ w t₀ g cs cl m m' K q := by
  rw [sol_eq_iSup_solN]
  exact iSup_mono fun n => solN_add_le_solL ρ w t₀ g hρ hw hg cs cl m m' n q

/-! ### The mean, with the first configuration fixed -/

section Mean

variable [SFinite lam] [SFinite ν] [MeasurableSingletonClass X] [IsSFiniteKernel N]

lemma lintegral_solL_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) (m : Measure (Atom X))
    [SFinite m] (K : ℕ) (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K q ∂P ≤ P univ * sol ρ w t₀ g cs m q := by
  induction K generalizing q with
  | zero => simp [solL]
  | succ K ih =>
    have hu := measurable_sol ρ w t₀ g hρ.measurable hw hg.measurable cs m
    have hZ := measurable_solK ρ w hρ.measurable hw cs m
    have hlinkL := measurable_linkL ρ w t₀ hρ.measurable hw cs cl m
    have hLk := measurable_solL_kernel ρ w t₀ g hρ.measurable hw hg.measurable cs cl m N K
    have hF1 : Measurable fun u : Atom X × Ω => linkL ρ w t₀ cs cl m q u.1
        * solL ρ w t₀ g cs cl m (N u.2) K (u.1.1, u.1.2.1) := by
      have h1 := hlinkL.comp (by fun_prop : Measurable fun u : Atom X × Ω => (q, u.1))
      have h2 := hLk.comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
      exact h1.mul h2
    have hpt : ∀ (p : Atom X) (ω : Ω), linkL ρ w t₀ cs cl m q p
          * solL ρ w t₀ g cs cl m (N ω + Measure.dirac p) K (p.1, p.2.1)
        = linkL ρ w t₀ cs cl m q p * solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) := fun p ω => by
      rw [solL_add_dirac ρ w t₀ g cs cl m (N ω) p K (p.1, p.2.1) le_rfl]
    have hF2 : Measurable fun u : Atom X × Ω => linkL ρ w t₀ cs cl m q u.1
        * solL ρ w t₀ g cs cl m (N u.2 + Measure.dirac u.1) K (u.1.1, u.1.2.1) := by
      have : (fun u : Atom X × Ω => linkL ρ w t₀ cs cl m q u.1
          * solL ρ w t₀ g cs cl m (N u.2 + Measure.dirac u.1) K (u.1.1, u.1.2.1))
          = fun u => linkL ρ w t₀ cs cl m q u.1
            * solL ρ w t₀ g cs cl m (N u.2) K (u.1.1, u.1.2.1) := funext fun u => hpt u.1 u.2
      rw [this]
      exact hF1
    have e : ∀ ω, solL ρ w t₀ g cs cl m (N ω) (K + 1) q
        = ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q
          + ∫⁻ p, linkL ρ w t₀ cs cl m q p
            * solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) ∂(N ω) := fun ω => rfl
    simp_rw [e]
    rw [lintegral_add_left measurable_const, lintegral_const,
      hM.mecke (fun p m' => linkL ρ w t₀ cs cl m q p * solL ρ w t₀ g cs cl m m' K (p.1, p.2.1))
        (fun p m' hp => by
          rw [show linkL ρ w t₀ cs cl m q p = 0 from
            ite_eq_right fun h => (not_lt.mpr hp) h.1, zero_mul]) hF1 hF2]
    have hb : ∫⁻ p, ∫⁻ ω, linkL ρ w t₀ cs cl m q p
          * solL ρ w t₀ g cs cl m (N ω + Measure.dirac p) K (p.1, p.2.1) ∂P
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        ≤ ∫⁻ p : Atom X, (if t₀ < p.1 ∧ p.1 < q.1 then w p.2.2
            * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1))))
              * (solK ρ w cs m (p.1, p.2.1) q * (P univ * sol ρ w t₀ g cs m (p.1, p.2.1))))
          else 0) ∂((volume : Measure ℝ).prod (lam.prod ν)) := by
      refine lintegral_mono fun p => ?_
      simp_rw [hpt p]
      have hω : Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) := by
        have h := hLk.comp
          (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((p.1, p.2.1), ω))
        exact h
      rw [lintegral_const_mul _ hω]
      unfold linkL
      by_cases hp : t₀ < p.1 ∧ p.1 < q.1
      · rw [ite_eq_left hp, ite_eq_left hp, mul_assoc, mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl (ih (p.1, p.2.1) hp.1.le)))
      · rw [ite_eq_right hp, ite_eq_right hp, zero_mul]
    refine (add_le_add le_rfl ((lintegral_mono' hdom (fun _ => le_rfl)).trans hb)).trans ?_
    have hG : Measurable fun z : ℝ × X => ENNReal.ofReal (Real.exp (-(cl * (q.1 - z.1))))
        * (solK ρ w cs m z q * (P univ * sol ρ w t₀ g cs m z)) := by
      have h1 := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, q))
      have h2 : Measurable fun z : ℝ × X =>
          ENNReal.ofReal (Real.exp (-(cl * (q.1 - z.1)))) := by fun_prop
      exact h2.mul (h1.mul (hu.const_mul _))
    rw [lintegral_intensity w t₀ hw hG q.1, hC]
    have hs_le : ∀ s ∈ Ioo t₀ q.1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(cl * (q.1 - s))))
          * (solK ρ w cs m (s, y) q * (P univ * sol ρ w t₀ g cs m (s, y))) ∂lam
        ≤ ENNReal.ofReal (Real.exp (-(cl * (q.1 - s)))) * (P univ * sol ρ w t₀ g cs m q) := by
      intro s hs
      have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q * sol ρ w t₀ g cs m (s, y) := by
        have h1 := hZ.comp (by fun_prop : Measurable fun y : X => ((s, y), q))
        have h2 := hu.comp (by fun_prop : Measurable fun y : X => (s, y))
        exact h1.mul h2
      have e2 : ∀ y, ENNReal.ofReal (Real.exp (-(cl * (q.1 - s))))
            * (solK ρ w cs m (s, y) q * (P univ * sol ρ w t₀ g cs m (s, y)))
          = ENNReal.ofReal (Real.exp (-(cl * (q.1 - s)))) * P univ
            * (solK ρ w cs m (s, y) q * sol ρ w t₀ g cs m (s, y)) := fun y => by ring
      simp_rw [e2]
      rw [lintegral_const_mul _ hmy, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (lintegral_solK_mul_sol_le ρ w t₀ g hρ hw hg cs m hs.1 q hs.2))
    have hE : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q.1 - s)))) := by
      fun_prop
    refine (add_le_add le_rfl (mul_le_mul' le_rfl
      (setLIntegral_mono' measurableSet_Ioo hs_le))).trans (le_of_eq ?_)
    rw [lintegral_mul_const _ hE, ← mul_assoc, lintegral_Ioo_exp_sub hcl hq]
    have hx : Real.exp (-(cl * (q.1 - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hcl (sub_nonneg.mpr hq)))
    have hone : ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
        + ENNReal.ofReal (1 - Real.exp (-(cl * (q.1 - t₀)))) = 1 := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hx)]
      simp
    calc ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q * P univ
          + ENNReal.ofReal (1 - Real.exp (-(cl * (q.1 - t₀)))) * (P univ * sol ρ w t₀ g cs m q)
        = (ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
            + ENNReal.ofReal (1 - Real.exp (-(cl * (q.1 - t₀)))))
          * (P univ * sol ρ w t₀ g cs m q) := by ring
      _ = P univ * sol ρ w t₀ g cs m q := by rw [hone, one_mul]

lemma lintegral_solL_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) (m : Measure (Atom X))
    [SFinite m] (K : ℕ) (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K q ∂P ≤ P univ * sol ρ w t₀ g cs m q :=
  lintegral_solL_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC m K q hq

/-- **Mean.** `E[sol (cs + cl) (m + N)(q)] ≤ P(Ω) sol cs m (q)` if `∫ w dν = cl`. -/
theorem lintegral_sol_add_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) (m : Measure (Atom X))
    [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ∂P ≤ P univ * sol ρ w t₀ g cs m q := by
  have hLk : ∀ K, Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K q := fun K => by
    have h := (measurable_solL_kernel ρ w t₀ g hρ.measurable hw hg.measurable cs cl m N K).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  calc ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ∂P
      ≤ ∫⁻ ω, ⨆ K, solL ρ w t₀ g cs cl m (N ω) K q ∂P :=
        lintegral_mono fun ω =>
          sol_add_le_iSup_solL ρ w t₀ g hρ.measurable hw hg.measurable cs cl m (N ω) q
    _ = ⨆ K, ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K q ∂P :=
        lintegral_iSup hLk (monotone_nat_of_le_succ fun K ω =>
          solL_le_succ ρ w t₀ g cs cl m (N ω) K q)
    _ ≤ _ := iSup_le fun K => lintegral_solL_le_spatial ρ w t₀ g hM hdom hρ hw hg cs hcl hC m K q hq

theorem lintegral_sol_add_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) (m : Measure (Atom X))
    [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ∂P ≤ P univ * sol ρ w t₀ g cs m q :=
  lintegral_sol_add_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC m q hq

end Mean

/-! ### The Picard iterates `BK` -/

/-- Measurability of `a ↦ ∫_{t₀}^{T(a)} ∫ F((r,v), a) lam(dv) dr`. -/
lemma measurable_lintegral_Ioo_lintegral [SFinite lam] {A : Type*} [MeasurableSpace A]
    {T : A → ℝ} (hT : Measurable T) {F : (ℝ × X) × A → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : A => ∫⁻ r in Ioo t₀ (T a), ∫⁻ v, F ((r, v), a) ∂lam := by
  have h0 : Measurable fun z : (A × ℝ) × X => F ((z.1.2, z.2), z.1.1) :=
    hF.comp (by fun_prop : Measurable fun z : (A × ℝ) × X => ((z.1.2, z.2), z.1.1))
  have h1 : Measurable fun u : A × ℝ => ∫⁻ v, F ((u.2, v), u.1) ∂lam := h0.lintegral_prod_right'
  have h2 : Measurable fun u : A × ℝ =>
      if t₀ < u.2 ∧ u.2 < T u.1 then ∫⁻ v, F ((u.2, v), u.1) ∂lam else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hT.comp measurable_fst))) h1 measurable_const
  have h3 : Measurable fun a : A =>
      ∫⁻ r, (if t₀ < r ∧ r < T a then ∫⁻ v, F ((r, v), a) ∂lam else 0) :=
    h2.lintegral_prod_right'
  have e : (fun a : A => ∫⁻ r in Ioo t₀ (T a), ∫⁻ v, F ((r, v), a) ∂lam)
      = fun a => ∫⁻ r, (if t₀ < r ∧ r < T a then ∫⁻ v, F ((r, v), a) ∂lam else 0) := by
    funext a
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases h : t₀ < r ∧ r < T a
    · rw [indicator_of_mem (show r ∈ Ioo t₀ (T a) from h), ite_eq_left h]
    · rw [indicator_of_notMem (show r ∉ Ioo t₀ (T a) from h), ite_eq_right h]
  rw [e]
  exact h3

/-- The Picard iterates of
`B(q) = u_m(q)^{1+θ} + κ ∫_{t₀}^{q.1} ∫ Z_m((r,v); q)^{1+θ} B(r,v) dv dr`. -/
noncomputable def BK (lam : Measure X) (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X)) :
    ℕ → ℝ × X → ℝ≥0∞
  | 0 => fun _ => 0
  | K + 1 => fun q => sol ρ w t₀ g cs m q ^ (1 + θ)
      + κ * ∫⁻ r in Ioo t₀ q.1, ∫⁻ v, solK ρ w cs m (r, v) q ^ (1 + θ)
          * BK lam cs θ κ m K (r, v) ∂lam

lemma BK_succ (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X)) (K : ℕ) (q : ℝ × X) :
    BK ρ w t₀ g lam cs θ κ m (K + 1) q = sol ρ w t₀ g cs m q ^ (1 + θ)
      + κ * ∫⁻ r in Ioo t₀ q.1, ∫⁻ v, solK ρ w cs m (r, v) q ^ (1 + θ)
          * BK ρ w t₀ g lam cs θ κ m K (r, v) ∂lam := rfl

lemma measurable_BK_kernel [SFinite lam]
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w)
    (hg : Measurable g) (cs θ : ℝ) (κ : ℝ≥0∞) (N : Kernel Ω (Atom X)) [IsSFiniteKernel N]
    (K : ℕ) : Measurable fun u : (ℝ × X) × Ω => BK ρ w t₀ g lam cs θ κ (N u.2) K u.1 := by
  induction K with
  | zero =>
    simp only [BK]
    exact measurable_const
  | succ K ih =>
    have hF : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) =>
        solK ρ w cs (N z.2.2) z.1 z.2.1 ^ (1 + θ) * BK ρ w t₀ g lam cs θ κ (N z.2.2) K z.1 := by
      have h1 := (measurable_solK_kernel ρ w hρ hw cs N).comp
        (by fun_prop : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) => ((z.1, z.2.1), z.2.2))
      have h2 := ih.comp
        (by fun_prop : Measurable fun z : (ℝ × X) × ((ℝ × X) × Ω) => (z.1, z.2.2))
      exact (h1.pow_const _).mul h2
    have h3 := measurable_lintegral_Ioo_lintegral (lam := lam) t₀
      (T := fun u : (ℝ × X) × Ω => u.1.1) (measurable_fst.comp measurable_fst) hF
    have h4 : Measurable fun u : (ℝ × X) × Ω => sol ρ w t₀ g cs (N u.2) u.1 ^ (1 + θ) :=
      (measurable_sol_kernel ρ w t₀ g hρ hw hg cs N).pow_const _
    simp only [BK_succ]
    exact h4.add (h3.const_mul κ)

lemma measurable_BK [SFinite lam] (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X))
    [SFinite m] (K : ℕ) : Measurable (BK ρ w t₀ g lam cs θ κ m K) := by
  have h := (measurable_BK_kernel ρ w t₀ g (lam := lam) hρ hw hg cs θ κ (Kernel.const Unit m)
    K).comp (measurable_id.prodMk measurable_const : Measurable fun q : ℝ × X => (q, ()))
  simp only [Function.comp_def, Kernel.const_apply] at h
  exact h

lemma BK_le_succ (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X)) (K : ℕ) (q : ℝ × X) :
    BK ρ w t₀ g lam cs θ κ m K q ≤ BK ρ w t₀ g lam cs θ κ m (K + 1) q := by
  induction K generalizing q with
  | zero =>
    simp only [BK]
    exact zero_le
  | succ K ih =>
    rw [BK_succ, BK_succ ρ w t₀ g cs θ κ m (K + 1)]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono fun r =>
      lintegral_mono fun v => mul_le_mul' le_rfl (ih _)))

/-- An atom at a time `≥ q.1` does not change `BK K (q)`. -/
lemma BK_add_dirac [MeasurableSingletonClass X] (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X))
    (p₀ : Atom X) (K : ℕ) (q : ℝ × X) (h : q.1 ≤ p₀.1) :
    BK ρ w t₀ g lam cs θ κ (m + Measure.dirac p₀) K q = BK ρ w t₀ g lam cs θ κ m K q := by
  induction K generalizing q with
  | zero => rfl
  | succ K ih =>
    rw [BK_succ, BK_succ, sol_add_dirac ρ w t₀ g cs m p₀ q h]
    congr 2
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => lintegral_congr fun v => ?_
    rw [ih (r, v) (hr.2.le.trans h)]
    congr 2
    exact sol_add_dirac ρ w r (kprof ρ r v) cs m p₀ q h

/-! ### The moment bound, with the first configuration fixed -/

lemma mul_rpow_self (x : ℝ≥0∞) {θ : ℝ} (h0 : 0 ≤ θ) : x * x ^ θ = x ^ (1 + θ) := by
  rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one h0, ENNReal.rpow_one]

lemma measurable_sol_add_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ) (m : Measure (Atom X)) [SFinite m]
    (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] :
    Measurable fun u : (ℝ × X) × Ω => sol ρ w t₀ g c (m + N u.2) u.1 := by
  have hK : ∀ ω, (Kernel.const Ω m + N) ω = m + N ω := fun ω => by
    rw [add_apply, Kernel.const_apply]
  have h := measurable_sol_kernel ρ w t₀ g hρ hw hg c (Kernel.const Ω m + N)
  simp only [hK] at h
  exact h

/-- `φ_K^q(z) = Z_m(z; q)^θ BK K (z)`. -/
noncomputable def phiK (lam : Measure X) (cs θ : ℝ) (κ : ℝ≥0∞) (m : Measure (Atom X)) (K : ℕ)
    (q : ℝ × X) (z : ℝ × X) : ℝ≥0∞ :=
  solK ρ w cs m z q ^ θ * BK ρ w t₀ g lam cs θ κ m K z

/-- Composition, integrated against `φ`:
`∫ Z_m((s,y); q') ∫_{t₀}^s ∫ Z_m((r,v); (s,y)) φ(r,v) dv dr dy ≤ ∫_{t₀}^s ∫ Z_m((r,v); q') φ(r,v)`. -/
lemma lintegral_solK_mul_lintegral_le_spatial [SFinite lam] {σ : Measure X} [SFinite σ] (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (cs : ℝ) (m : Measure (Atom X)) [SFinite m] {φ : ℝ × X → ℝ≥0∞}
    (hφ : Measurable φ) {s : ℝ} (q' : ℝ × X) (hsq : s < q'.1) :
    ∫⁻ y, solK ρ w cs m (s, y) q'
        * (∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y) * φ (r, v) ∂σ) ∂lam
      ≤ ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) q' * φ (r, v) ∂σ := by
  have hZ := measurable_solK ρ w hρ.measurable hw cs m
  have hZy : Measurable fun y : X => solK ρ w cs m (s, y) q' := by
    have h := hZ.comp (by fun_prop : Measurable fun y : X => ((s, y), q'))
    exact h
  have hm1 : ∀ y, Measurable fun z : ℝ × X => solK ρ w cs m z (s, y) * φ z := fun y => by
    have h := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, (s, y)))
    exact h.mul hφ
  have e1 : ∀ y, solK ρ w cs m (s, y) q'
        * (∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y) * φ (r, v) ∂σ)
      = ∫⁻ z, solK ρ w cs m (s, y) q' * (solK ρ w cs m z (s, y) * φ z)
          ∂((volume.restrict (Ioo t₀ s)).prod σ) := by
    intro y
    rw [lintegral_const_mul _ (hm1 y), lintegral_prod _ (hm1 y).aemeasurable]
  have hJ : Measurable fun u : X × (ℝ × X) =>
      solK ρ w cs m (s, u.1) q' * (solK ρ w cs m u.2 (s, u.1) * φ u.2) := by
    have h1 := hZy.comp (measurable_fst : Measurable fun u : X × (ℝ × X) => u.1)
    have h2 := hZ.comp (by fun_prop : Measurable fun u : X × (ℝ × X) => (u.2, (s, u.1)))
    have h3 := hφ.comp (measurable_snd : Measurable fun u : X × (ℝ × X) => u.2)
    exact h1.mul (h2.mul h3)
  have hsw : ∫⁻ y, ∫⁻ z, solK ρ w cs m (s, y) q' * (solK ρ w cs m z (s, y) * φ z)
        ∂((volume.restrict (Ioo t₀ s)).prod σ) ∂lam
      = ∫⁻ z, ∫⁻ y, solK ρ w cs m (s, y) q' * (solK ρ w cs m z (s, y) * φ z) ∂lam
        ∂((volume.restrict (Ioo t₀ s)).prod σ) :=
    lintegral_lintegral_swap hJ.aemeasurable
  have hm2 : ∀ z : ℝ × X, Measurable fun y : X =>
      solK ρ w cs m (s, y) q' * solK ρ w cs m z (s, y) := fun z => by
    have h := hZ.comp (by fun_prop : Measurable fun y : X => (z, (s, y)))
    exact hZy.mul h
  have e2 : ∀ z : ℝ × X, ∫⁻ y, solK ρ w cs m (s, y) q' * (solK ρ w cs m z (s, y) * φ z) ∂lam
      = φ z * ∫⁻ y, solK ρ w cs m (s, y) q' * solK ρ w cs m z (s, y) ∂lam := by
    intro z
    rw [← lintegral_const_mul _ (hm2 z)]
    refine lintegral_congr fun y => ?_
    ring
  have hm3 : Measurable fun z : ℝ × X =>
      φ z * ∫⁻ y, solK ρ w cs m (s, y) q' * solK ρ w cs m z (s, y) ∂lam := by
    have h0 : Measurable fun u : (ℝ × X) × X =>
        solK ρ w cs m (s, u.2) q' * solK ρ w cs m u.1 (s, u.2) := by
      have h1 := hZy.comp (measurable_snd : Measurable fun u : (ℝ × X) × X => u.2)
      have h2 := hZ.comp (by fun_prop : Measurable fun u : (ℝ × X) × X => (u.1, (s, u.2)))
      exact h1.mul h2
    exact hφ.mul h0.lintegral_prod_right'
  simp_rw [e1]
  rw [hsw]
  simp_rw [e2]
  rw [lintegral_prod _ hm3.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => lintegral_mono fun v => ?_
  rw [mul_comm]
  exact mul_le_mul' (lintegral_solK_mul_sol_le ρ w r (kprof ρ r v) hρ hw
    (isHarmonic_kprof ρ hρ r v) cs m hr.2 q' hsq) le_rfl

lemma lintegral_solK_mul_lintegral_le [SFinite lam] (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (cs : ℝ) (m : Measure (Atom X)) [SFinite m] {φ : ℝ × X → ℝ≥0∞}
    (hφ : Measurable φ) {s : ℝ} (q' : ℝ × X) (hsq : s < q'.1) :
    ∫⁻ y, solK ρ w cs m (s, y) q'
        * (∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y) * φ (r, v) ∂lam) ∂lam
      ≤ ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) q' * φ (r, v) ∂lam :=
  lintegral_solK_mul_lintegral_le_spatial ρ w t₀ hρ hw cs m hφ q' hsq

section MomentMedium

variable [SFinite lam] [SFinite ν] [MeasurableSingletonClass X] [IsSFiniteKernel N]

/-- `E[sol (cs + cl) (m + N)(q)^θ] ≤ P(Ω) sol cs m (q)^θ`. -/
lemma lintegral_sol_add_rpow_theta_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P ≤ P univ * sol ρ w t₀ g cs m q ^ θ := by
  have hU : Measurable fun ω : Ω => sol ρ w t₀ g (cs + cl) (m + N ω) q := by
    have h := (measurable_sol_add_kernel ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl) m
      N).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have h := lintegral_mul_rpow_le (μ := P) (G := fun _ => 1) measurable_const hU h0 h1
  simp only [one_mul, lintegral_one] at h
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow
    (lintegral_sol_add_le_spatial ρ w t₀ g hM hdom hρ hw hg cs hcl hC m q hq) h0.le) le_rfl).trans
    (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_right_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ h0.le (by linarith : (0 : ℝ) ≤ 1 - θ),
    show θ + (1 - θ) = 1 by ring, ENNReal.rpow_one]

lemma lintegral_sol_add_rpow_theta_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P ≤ P univ * sol ρ w t₀ g cs m q ^ θ :=
  lintegral_sol_add_rpow_theta_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC h0 h1 m q hq

/-- Adding the atom `p`, `t₀ < p.1 < q.1`, of the random configuration, and taking the mean. -/
lemma lintegral_solL_mul_sol_add_dirac_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q : ℝ × X) (p : Atom X)
    (hp : t₀ < p.1) (hpq : p.1 < q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + (N ω + Measure.dirac p)) q ^ θ ∂P
      ≤ ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
          * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
        + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
          * ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
              * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P := by
  have hL : Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) := by
    have h := (measurable_solL_kernel ρ w t₀ g hρ.measurable hw hg.measurable cs cl m N K).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((p.1, p.2.1), ω))
    exact h
  have hU : ∀ a : ℝ × X, Measurable fun ω : Ω => sol ρ w t₀ g (cs + cl) (m + N ω) a :=
    fun a => by
      have h := (measurable_sol_add_kernel ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl) m
        N).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (a, ω))
      exact h
  have hK : IsHarmonic ρ lam p.1 (kprof ρ p.1 p.2.1) := isHarmonic_kprof ρ hρ p.1 p.2.1
  have hZZ : Measurable fun ω : Ω =>
      sol ρ w p.1 (kprof ρ p.1 p.2.1) (cs + cl) (m + N ω) q := by
    have h := (measurable_sol_add_kernel ρ w p.1 (kprof ρ p.1 p.2.1) hρ.measurable hw
      hK.measurable (cs + cl) m N).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hG : Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
      * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ := hL.mul ((hU _).pow_const θ)
  have hA : Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
      * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ := hL.mul ((hU q).pow_const θ)
  have hB : Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
      * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ
      * sol ρ w p.1 (kprof ρ p.1 p.2.1) (cs + cl) (m + N ω) q ^ θ := hG.mul (hZZ.pow_const θ)
  have hpt : ∀ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + (N ω + Measure.dirac p)) q ^ θ
      ≤ solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ
        + w p.2.2 ^ θ * (solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
            * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ
          * sol ρ w p.1 (kprof ρ p.1 p.2.1) (cs + cl) (m + N ω) q ^ θ) := by
    intro ω
    have h := sol_add_dirac_le ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl) (m + N ω) p hp
      q hpq
    rw [add_assoc] at h
    refine (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow h h0.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1.le))).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le]
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hA, lintegral_const_mul _ hB]
  refine add_le_add le_rfl ?_
  have hH := lintegral_mul_rpow_le (μ := P) hG hZZ h0 h1
  have hMw : MeckeAfter p.1 N (P.withDensity fun ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
      * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ)
      μ :=
    (hM.mono hp.le).withDensity
      (fun m' => solL ρ w t₀ g cs cl m m' K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + m') (p.1, p.2.1) ^ θ) hG
      (fun ω p' hp' => by
        rw [solL_add_dirac ρ w t₀ g cs cl m (N ω) p' K (p.1, p.2.1) hp'.le, ← add_assoc,
          sol_add_dirac ρ w t₀ g (cs + cl) (m + N ω) p' (p.1, p.2.1) hp'.le])
  have hmean : ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ
        * sol ρ w p.1 (kprof ρ p.1 p.2.1) (cs + cl) (m + N ω) q ∂P
      ≤ (∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
          * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P)
        * solK ρ w cs m (p.1, p.2.1) q := by
    have h := lintegral_sol_add_le_spatial ρ w p.1 (kprof ρ p.1 p.2.1) hMw hdom hρ hw hK cs hcl hC m q hpq.le
    rw [lintegral_withDensity_eq_lintegral_mul _ hG hZZ, withDensity_univ] at h
    exact h
  refine (mul_le_mul' le_rfl (hH.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow hmean h0.le) le_rfl))).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_right_comm (_ ^ θ) (_ ^ θ) (_ ^ (1 - θ)),
    ← ENNReal.rpow_add_of_nonneg _ _ h0.le (by linarith : (0 : ℝ) ≤ 1 - θ),
    show θ + (1 - θ) = 1 by ring, ENNReal.rpow_one]
  ring

lemma lintegral_solL_mul_sol_add_dirac_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q : ℝ × X) (p : Atom X)
    (hp : t₀ < p.1) (hpq : p.1 < q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + (N ω + Measure.dirac p)) q ^ θ ∂P
      ≤ ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
          * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
        + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
          * ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
              * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P :=
  lintegral_solL_mul_sol_add_dirac_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC h0 h1 m K q p hp hpq

end MomentMedium

lemma measurable_intensity_integrand {w' : ℝ → ℝ≥0∞} (hw' : Measurable w') {G : ℝ × X → ℝ≥0∞}
    (hG : Measurable G) (T : ℝ) : Measurable fun p : Atom X =>
      if t₀ < p.1 ∧ p.1 < T then w' p.2.2 * G (p.1, p.2.1) else 0 := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  · exact (hw'.comp (by fun_prop : Measurable fun p : Atom X => p.2.2)).mul
      (hG.comp (by fun_prop : Measurable fun p : Atom X => (p.1, p.2.1)))

lemma BK_succ_eq (cs : ℝ) {θ : ℝ} (h0 : 0 < θ) (κ : ℝ≥0∞) (m : Measure (Atom X)) (K : ℕ)
    (a : ℝ × X) :
    sol ρ w t₀ g cs m a * sol ρ w t₀ g cs m a ^ θ
        + κ * ∫⁻ r in Ioo t₀ a.1, ∫⁻ v, solK ρ w cs m (r, v) a
            * phiK ρ w t₀ g lam cs θ κ m K a (r, v) ∂lam
      = BK ρ w t₀ g lam cs θ κ m (K + 1) a := by
  rw [BK_succ, mul_rpow_self _ h0.le]
  congr 2
  refine lintegral_congr fun r => lintegral_congr fun v => ?_
  unfold phiK
  rw [← mul_assoc, mul_rpow_self _ h0.le]

section MomentMedium2

variable [SFinite lam] [SFinite ν] [MeasurableSingletonClass X] [IsSFiniteKernel N]

/-- The Mecke equation at the last atom of the random configuration. -/
lemma lintegral_solL_succ_mul_sol_rpow_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q' q : ℝ × X) (hq' : t₀ ≤ q'.1)
    (hq : q'.1 ≤ q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) (K + 1) q' * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
      ≤ ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀)))) * sol ρ w t₀ g cs m q'
          * (P univ * sol ρ w t₀ g cs m q ^ θ)
        + ∫⁻ p, linkL ρ w t₀ cs cl m q' p
            * (∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
                * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
              + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
                * ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
                    * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P)
          ∂μ := by
  have hU : Measurable fun ω : Ω => sol ρ w t₀ g (cs + cl) (m + N ω) q := by
    have h := (measurable_sol_add_kernel ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl) m
      N).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hΨ : Measurable fun ω : Ω => sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ := hU.pow_const θ
  have hK' : ∀ u : Atom X × Ω,
      (N.comap Prod.snd measurable_snd + Kernel.deterministic Prod.fst measurable_fst :
        Kernel (Atom X × Ω) (Atom X)) u = N u.2 + Measure.dirac u.1 := fun u => by
    rw [add_apply, Kernel.comap_apply, Kernel.deterministic_apply]
  have hUδ : Measurable fun u : Atom X × Ω =>
      sol ρ w t₀ g (cs + cl) (m + (N u.2 + Measure.dirac u.1)) q := by
    have h := (measurable_sol_add_kernel ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl) m
      (N.comap Prod.snd measurable_snd + Kernel.deterministic Prod.fst measurable_fst :
        Kernel (Atom X × Ω) (Atom X))).comp
      (measurable_const.prodMk measurable_id : Measurable fun u : Atom X × Ω => (q, u))
    simp only [Function.comp_def, hK'] at h
    exact h
  have hlk : Measurable fun u : Atom X × Ω => linkL ρ w t₀ cs cl m q' u.1 := by
    have h := (measurable_linkL ρ w t₀ hρ.measurable hw cs cl m).comp
      (by fun_prop : Measurable fun u : Atom X × Ω => (q', u.1))
    exact h
  have hLN : Measurable fun u : Atom X × Ω =>
      solL ρ w t₀ g cs cl m (N u.2) K (u.1.1, u.1.2.1) := by
    have h := (measurable_solL_kernel ρ w t₀ g hρ.measurable hw hg.measurable cs cl m N K).comp
      (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
    exact h
  have hLδ : Measurable fun u : Atom X × Ω =>
      solL ρ w t₀ g cs cl m (N u.2 + Measure.dirac u.1) K (u.1.1, u.1.2.1) := by
    have e : (fun u : Atom X × Ω =>
        solL ρ w t₀ g cs cl m (N u.2 + Measure.dirac u.1) K (u.1.1, u.1.2.1))
        = fun u => solL ρ w t₀ g cs cl m (N u.2) K (u.1.1, u.1.2.1) :=
      funext fun u => solL_add_dirac ρ w t₀ g cs cl m (N u.2) u.1 K (u.1.1, u.1.2.1) le_rfl
    rw [e]
    exact hLN
  have hF1 : Measurable fun u : Atom X × Ω => linkL ρ w t₀ cs cl m q' u.1
      * solL ρ w t₀ g cs cl m (N u.2) K (u.1.1, u.1.2.1)
      * sol ρ w t₀ g (cs + cl) (m + N u.2) q ^ θ :=
    (hlk.mul hLN).mul ((hU.comp measurable_snd).pow_const θ)
  have hF2 : Measurable fun u : Atom X × Ω => linkL ρ w t₀ cs cl m q' u.1
      * solL ρ w t₀ g cs cl m (N u.2 + Measure.dirac u.1) K (u.1.1, u.1.2.1)
      * sol ρ w t₀ g (cs + cl) (m + (N u.2 + Measure.dirac u.1)) q ^ θ :=
    (hlk.mul hLδ).mul (hUδ.pow_const θ)
  have e1 : ∀ ω, solL ρ w t₀ g cs cl m (N ω) (K + 1) q'
        * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ
      = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀)))) * sol ρ w t₀ g cs m q'
          * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ
        + ∫⁻ p, linkL ρ w t₀ cs cl m q' p * solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
            * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂(N ω) := by
    intro ω
    have hmω : Measurable fun p : Atom X => linkL ρ w t₀ cs cl m q' p
        * solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) := by
      have h := (hlk.mul hLN).comp
        (measurable_id.prodMk measurable_const : Measurable fun p : Atom X => (p, ω))
      exact h
    have e : solL ρ w t₀ g cs cl m (N ω) (K + 1) q'
        = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀)))) * sol ρ w t₀ g cs m q'
          + ∫⁻ p, linkL ρ w t₀ cs cl m q' p
            * solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1) ∂(N ω) := rfl
    rw [e, add_mul, lintegral_mul_const _ hmω]
  simp_rw [e1]
  rw [lintegral_add_left (hΨ.const_mul _), lintegral_const_mul _ hΨ,
    hM.mecke (fun p m' => linkL ρ w t₀ cs cl m q' p * solL ρ w t₀ g cs cl m m' K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + m') q ^ θ)
      (fun p m' hp => by
        rw [show linkL ρ w t₀ cs cl m q' p = 0 from
          ite_eq_right fun h => (not_lt.mpr hp) h.1, zero_mul, zero_mul]) hF1 hF2]
  refine add_le_add (mul_le_mul' le_rfl (lintegral_sol_add_rpow_theta_le_spatial ρ w t₀ g hM hdom hρ hw hg
    cs hcl hC h0 h1 m q (hq'.trans hq))) (lintegral_mono fun p => ?_)
  by_cases hp : t₀ < p.1 ∧ p.1 < q'.1
  · have hω : Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
        * sol ρ w t₀ g (cs + cl) (m + (N ω + Measure.dirac p)) q ^ θ := by
      have h1 := hLN.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω))
      have h2 := hUδ.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p, ω))
      exact h1.mul (h2.pow_const θ)
    have e : ∀ ω, linkL ρ w t₀ cs cl m q' p
          * solL ρ w t₀ g cs cl m (N ω + Measure.dirac p) K (p.1, p.2.1)
          * sol ρ w t₀ g (cs + cl) (m + (N ω + Measure.dirac p)) q ^ θ
        = linkL ρ w t₀ cs cl m q' p * (solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
          * sol ρ w t₀ g (cs + cl) (m + (N ω + Measure.dirac p)) q ^ θ) := by
      intro ω
      rw [solL_add_dirac ρ w t₀ g cs cl m (N ω) p K (p.1, p.2.1) le_rfl, mul_assoc]
    simp_rw [e]
    rw [lintegral_const_mul _ hω]
    exact mul_le_mul' le_rfl (lintegral_solL_mul_sol_add_dirac_le_spatial ρ w t₀ g hM hdom hρ hw hg cs hcl hC
      h0 h1 m K q p hp.1 (hp.2.trans_le hq))
  · rw [show linkL ρ w t₀ cs cl m q' p = 0 from ite_eq_right hp]
    simp

lemma lintegral_solL_succ_mul_sol_rpow_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q' q : ℝ × X) (hq' : t₀ ≤ q'.1)
    (hq : q'.1 ≤ q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) (K + 1) q' * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
      ≤ ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀)))) * sol ρ w t₀ g cs m q'
          * (P univ * sol ρ w t₀ g cs m q ^ θ)
        + ∫⁻ p, linkL ρ w t₀ cs cl m q' p
            * (∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
                * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
              + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
                * ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
                    * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P)
          ∂((volume : Measure ℝ).prod (lam.prod ν)) :=
  lintegral_solL_succ_mul_sol_rpow_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC h0 h1 m K q' q hq' hq

/-- **Induction over the number of atoms of the random configuration.** -/
theorem lintegral_solL_mul_sol_rpow_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1)
    {σ : Measure X} [SFinite σ] {κ : ℝ≥0∞} {T : ℝ}
    (hκ : ∀ (v : ℝ) (_ : v ≤ T) (F : ℝ × X → ℝ≥0∞), Measurable F →
      (∫⁻ p : Atom X, if t₀ < p.1 ∧ p.1 < v then w p.2.2 ^ (1 + θ) * F (p.1,p.2.1) else 0 ∂μ)
        ≤ κ * ∫⁻ s in Ioo t₀ v, ∫⁻ y, F (s,y) ∂σ)
    (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q' q : ℝ × X) (hq' : t₀ ≤ q'.1)
    (hq : q'.1 ≤ q.1) (hT : q.1 ≤ T) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K q' * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
      ≤ P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ
        + κ * ∫⁻ r in Ioo t₀ q'.1, ∫⁻ v, solK ρ w cs m (r, v) q'
            * phiK ρ w t₀ g σ cs θ κ m K q (r, v) ∂σ) := by
  induction K generalizing q' q with
  | zero => simp [solL]
  | succ K ih =>
    have hu := measurable_sol ρ w t₀ g hρ.measurable hw hg.measurable cs m
    have hZ := measurable_solK ρ w hρ.measurable hw cs m
    have hB : ∀ J, Measurable (BK ρ w t₀ g σ cs θ κ m J) := fun J =>
      measurable_BK ρ w t₀ g hρ.measurable hw hg.measurable cs θ κ m J
    have hφ : ∀ J (a : ℝ × X), Measurable (phiK ρ w t₀ g σ cs θ κ m J a) := fun J a => by
      have h1 := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, a))
      exact (h1.pow_const θ).mul (hB J)
    have hZq' : Measurable fun z : ℝ × X => solK ρ w cs m z q' := by
      have h := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, q'))
      exact h
    have hZq : Measurable fun z : ℝ × X => solK ρ w cs m z q := by
      have h := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, q))
      exact h
    have hJm : Measurable fun a : ℝ × X => ∫⁻ r in Ioo t₀ a.1, ∫⁻ v,
        solK ρ w cs m (r, v) a * phiK ρ w t₀ g σ cs θ κ m K q (r, v) ∂σ := by
      have hF : Measurable fun z : (ℝ × X) × (ℝ × X) =>
          solK ρ w cs m z.1 z.2 * phiK ρ w t₀ g σ cs θ κ m K q z.1 :=
        hZ.mul ((hφ K q).comp measurable_fst)
      have h := measurable_lintegral_Ioo_lintegral (lam := σ) t₀ (T := fun a : ℝ × X => a.1)
        (F := fun z : (ℝ × X) × (ℝ × X) =>
          solK ρ w cs m z.1 z.2 * phiK ρ w t₀ g σ cs θ κ m K q z.1) measurable_fst hF
      exact h
    have hEz : Measurable fun z : ℝ × X =>
        ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) := by fun_prop
    obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ × X → ℝ≥0∞, G1 = fun z =>
        ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) * (solK ρ w cs m z q'
          * (P univ * (sol ρ w t₀ g cs m z * sol ρ w t₀ g cs m q ^ θ))) := ⟨_, rfl⟩
    obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ × X → ℝ≥0∞, G2 = fun z =>
        ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) * (solK ρ w cs m z q'
          * (P univ * (κ * ∫⁻ r in Ioo t₀ z.1, ∫⁻ v, solK ρ w cs m (r, v) z
              * phiK ρ w t₀ g σ cs θ κ m K q (r, v) ∂σ))) := ⟨_, rfl⟩
    obtain ⟨G3, hG3⟩ : ∃ G3 : ℝ × X → ℝ≥0∞, G3 = fun z =>
        ENNReal.ofReal (Real.exp (-(cl * (q'.1 - z.1)))) * (solK ρ w cs m z q'
          * (solK ρ w cs m z q ^ θ * (P univ * BK ρ w t₀ g σ cs θ κ m (K + 1) z))) := ⟨_, rfl⟩
    have hG1m : Measurable G1 := by
      rw [hG1]
      exact hEz.mul (hZq'.mul ((hu.mul_const _).const_mul _))
    have hG2m : Measurable G2 := by
      rw [hG2]
      exact hEz.mul (hZq'.mul ((hJm.const_mul _).const_mul _))
    have hG3m : Measurable G3 := by
      rw [hG3]
      exact hEz.mul (hZq'.mul ((hZq.pow_const θ).mul ((hB (K + 1)).const_mul _)))
    refine (lintegral_solL_succ_mul_sol_rpow_le_spatial ρ w t₀ g hM hdom hρ hw hg cs hcl hC h0 h1 m K q' q hq'
      hq).trans ?_
    have hint : ∀ p : Atom X, linkL ρ w t₀ cs cl m q' p
          * (∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
              * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
            + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
              * ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
                  * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P)
        ≤ (if t₀ < p.1 ∧ p.1 < q'.1 then w p.2.2 * G1 (p.1, p.2.1) else 0)
          + (if t₀ < p.1 ∧ p.1 < q'.1 then w p.2.2 * G2 (p.1, p.2.1) else 0)
          + (if t₀ < p.1 ∧ p.1 < q'.1 then w p.2.2 ^ (1 + θ) * G3 (p.1, p.2.1) else 0) := by
      intro p
      by_cases hp : t₀ < p.1 ∧ p.1 < q'.1
      · have i1 := ih (p.1, p.2.1) q hp.1.le (hp.2.le.trans hq) hT
        have i2 := ih (p.1, p.2.1) (p.1, p.2.1) hp.1.le le_rfl ((hp.2.le.trans hq).trans hT)
        rw [BK_succ_eq ρ w t₀ g (lam := σ) cs h0 κ m K (p.1, p.2.1)] at i2
        rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
          show linkL ρ w t₀ cs cl m q' p = w p.2.2
            * (ENNReal.ofReal (Real.exp (-(cl * (q'.1 - p.1)))) * solK ρ w cs m (p.1, p.2.1) q')
            from ite_eq_left hp]
        refine (mul_le_mul' le_rfl (add_le_add i1 (mul_le_mul' le_rfl i2))).trans (le_of_eq ?_)
        simp only [hG1, hG2, hG3]
        rw [← mul_rpow_self (w p.2.2) h0.le]
        ring
      · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp,
          show linkL ρ w t₀ cs cl m q' p = 0 from ite_eq_right hp]
        simp
    have hw' : Measurable fun z : ℝ => w z ^ (1 + θ) := hw.pow_const _
    have hsum : ∫⁻ p, linkL ρ w t₀ cs cl m q' p
          * (∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
              * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
            + w p.2.2 ^ θ * solK ρ w cs m (p.1, p.2.1) q ^ θ
              * ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K (p.1, p.2.1)
                  * sol ρ w t₀ g (cs + cl) (m + N ω) (p.1, p.2.1) ^ θ ∂P)
          ∂μ
        ≤ ENNReal.ofReal cl * (∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G1 (s, y) ∂lam)
          + ENNReal.ofReal cl * (∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G2 (s, y) ∂lam)
          + κ * (∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G3 (s, y) ∂σ) := by
      refine (lintegral_mono hint).trans ?_
      rw [lintegral_add_right _ (measurable_intensity_integrand t₀ hw' hG3m q'.1),
        lintegral_add_right _ (measurable_intensity_integrand t₀ hw hG2m q'.1)]
      refine add_le_add (add_le_add ?_ ?_) (hκ _ (hq.trans hT) G3 hG3m)
      · exact (lintegral_mono' hdom (fun _ => le_rfl)).trans_eq (by rw [lintegral_intensity w t₀ hw hG1m q'.1,hC])
      · exact (lintegral_mono' hdom (fun _ => le_rfl)).trans_eq (by rw [lintegral_intensity w t₀ hw hG2m q'.1,hC])
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ≥0∞, Φ = fun r => ∫⁻ v, solK ρ w cs m (r, v) q'
        * phiK ρ w t₀ g σ cs θ κ m (K + 1) q (r, v) ∂σ := ⟨_, rfl⟩
    have hΦm : Measurable Φ := by
      rw [hΦ]
      have h0' : Measurable fun z : ℝ × X =>
          solK ρ w cs m z q' * phiK ρ w t₀ g σ cs θ κ m (K + 1) q z := hZq'.mul (hφ (K + 1) q)
      exact h0'.lintegral_prod_right'
    have hE : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) := by
      fun_prop
    have hT1 : ∀ s ∈ Ioo t₀ q'.1, ∫⁻ y, G1 (s, y) ∂lam
        ≤ ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
          * (P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)) := by
      intro s hs
      have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q' * sol ρ w t₀ g cs m (s, y) := by
        have h1 := hZq'.comp (by fun_prop : Measurable fun y : X => (s, y))
        have h2 := hu.comp (by fun_prop : Measurable fun y : X => (s, y))
        exact h1.mul h2
      have e : ∀ y, G1 (s, y) = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * P univ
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
        ≤ ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
          * (P univ * (κ * ∫⁻ r in Ioo t₀ s, Φ r)) := by
      intro s hs
      have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q'
          * ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y)
              * phiK ρ w t₀ g σ cs θ κ m K q (r, v) ∂σ := by
        have h1 := hZq'.comp (by fun_prop : Measurable fun y : X => (s, y))
        have h2 := hJm.comp (by fun_prop : Measurable fun y : X => (s, y))
        exact h1.mul h2
      have e : ∀ y, G2 (s, y) = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * P univ * κ
          * (solK ρ w cs m (s, y) q' * ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) (s, y)
              * phiK ρ w t₀ g σ cs θ κ m K q (r, v) ∂σ) := fun y => by
        simp only [hG2]
        ring
      simp_rw [e]
      rw [lintegral_const_mul _ hmy]
      have hle : ∫⁻ r in Ioo t₀ s, ∫⁻ v, solK ρ w cs m (r, v) q'
            * phiK ρ w t₀ g σ cs θ κ m K q (r, v) ∂σ ≤ ∫⁻ r in Ioo t₀ s, Φ r := by
        rw [hΦ]
        exact lintegral_mono fun r => lintegral_mono fun v => mul_le_mul' le_rfl
          (mul_le_mul' le_rfl (BK_le_succ ρ w t₀ g (lam := σ) cs θ κ m K (r, v)))
      refine (mul_le_mul' le_rfl ((lintegral_solK_mul_lintegral_le_spatial ρ w t₀ hρ hw cs m (hφ K q) q'
        hs.2).trans hle)).trans (le_of_eq ?_)
      ring
    have hT3 : ∀ s : ℝ, ∫⁻ y, G3 (s, y) ∂σ
        = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * (P univ * Φ s) := by
      intro s
      have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q'
          * phiK ρ w t₀ g σ cs θ κ m (K + 1) q (s, y) := by
        have h := (hZq'.mul (hφ (K + 1) q)).comp (by fun_prop : Measurable fun y : X => (s, y))
        exact h
      have e : ∀ y, G3 (s, y) = ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * P univ
          * (solK ρ w cs m (s, y) q' * phiK ρ w t₀ g σ cs θ κ m (K + 1) q (s, y)) := fun y => by
        simp only [hG3, phiK]
        ring
      simp_rw [e]
      rw [lintegral_const_mul _ hmy, hΦ]
      ring
    have hgoal : ∫⁻ r in Ioo t₀ q'.1, ∫⁻ v, solK ρ w cs m (r, v) q'
          * phiK ρ w t₀ g σ cs θ κ m (K + 1) q (r, v) ∂σ = ∫⁻ r in Ioo t₀ q'.1, Φ r := by
      rw [hΦ]
    rw [hgoal]
    have hx : Real.exp (-(cl * (q'.1 - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hcl (sub_nonneg.mpr hq')))
    have hone : ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀))))
        + ENNReal.ofReal (1 - Real.exp (-(cl * (q'.1 - t₀)))) = 1 := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hx)]
      simp
    have hEJ : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
        * ∫⁻ r in Ioo t₀ s, Φ r := hE.mul (measurable_lintegral_Ioo t₀ hΦm)
    have hEΦ : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s :=
      hE.mul hΦm
    have h1D := lintegral_Ioo_exp_mul_lintegral_Ioo t₀ hcl hΦm q'.1
    have hI1 : ∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G1 (s, y) ∂lam
        ≤ (∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))))
          * (P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)) := by
      rw [← lintegral_mul_const _ hE]
      exact setLIntegral_mono' measurableSet_Ioo hT1
    have hI2 : ∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G2 (s, y) ∂lam
        ≤ P univ * κ * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s))))
          * ∫⁻ r in Ioo t₀ s, Φ r := by
      rw [← lintegral_const_mul _ hEJ]
      refine (setLIntegral_mono' measurableSet_Ioo hT2).trans (le_of_eq ?_)
      refine lintegral_congr fun s => ?_
      ring
    have hI3 : ∫⁻ s in Ioo t₀ q'.1, ∫⁻ y, G3 (s, y) ∂σ
        = P univ * ∫⁻ s in Ioo t₀ q'.1, ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s := by
      rw [← lintegral_const_mul _ hEΦ]
      refine lintegral_congr fun s => ?_
      rw [hT3 s]
      ring
    refine (add_le_add le_rfl hsum).trans ?_
    rw [hI3]
    refine (add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hI1)
      (mul_le_mul' le_rfl hI2)) le_rfl)).trans (le_of_eq ?_)
    calc ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀)))) * sol ρ w t₀ g cs m q'
            * (P univ * sol ρ w t₀ g cs m q ^ θ)
          + (ENNReal.ofReal cl * ((∫⁻ s in Ioo t₀ q'.1,
                ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))))
              * (P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)))
            + ENNReal.ofReal cl * (P univ * κ * ∫⁻ s in Ioo t₀ q'.1,
                ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * ∫⁻ r in Ioo t₀ s, Φ r)
            + κ * (P univ * ∫⁻ s in Ioo t₀ q'.1,
                ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s))
        = P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ)
            * (ENNReal.ofReal (Real.exp (-(cl * (q'.1 - t₀))))
              + ENNReal.ofReal cl * ∫⁻ s in Ioo t₀ q'.1,
                  ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))))
          + P univ * κ * (ENNReal.ofReal cl * (∫⁻ s in Ioo t₀ q'.1,
                ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * ∫⁻ r in Ioo t₀ s, Φ r)
              + ∫⁻ s in Ioo t₀ q'.1,
                ENNReal.ofReal (Real.exp (-(cl * (q'.1 - s)))) * Φ s) := by ring
      _ = P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ
            + κ * ∫⁻ r in Ioo t₀ q'.1, Φ r) := by
          rw [lintegral_Ioo_exp_sub hcl hq', hone, h1D]
          ring

theorem lintegral_solL_mul_sol_rpow_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (K : ℕ) (q' q : ℝ × X) (hq' : t₀ ≤ q'.1)
    (hq : q'.1 ≤ q.1) :
    ∫⁻ ω, solL ρ w t₀ g cs cl m (N ω) K q' * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ ∂P
      ≤ P univ * (sol ρ w t₀ g cs m q' * sol ρ w t₀ g cs m q ^ θ
        + (∫⁻ z, w z ^ (1 + θ) ∂ν) * ∫⁻ r in Ioo t₀ q'.1, ∫⁻ v, solK ρ w cs m (r, v) q'
            * phiK ρ w t₀ g lam cs θ (∫⁻ z, w z ^ (1 + θ) ∂ν) m K q (r, v) ∂lam) :=
  lintegral_solL_mul_sol_rpow_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC h0 h1
    (T := q.1) (fun v _ _ hF => (lintegral_intensity (fun z => w z ^ (1 + θ)) t₀ (hw.pow_const _) hF v).le) m K q' q hq' hq le_rfl

/-- Moment bound up to T for a dominated intensity. The transition density is relative
to lam. The bound on the higher mark moment supplies a second spatial measure σ
for the Picard iterates. The compensator is that of the dominating product intensity. -/
theorem lintegral_sol_add_rpow_le_spatial
    (hM : MeckeAfter t₀ N P μ) (hdom : μ ≤ ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1)
    {σ : Measure X} [SFinite σ] {κ : ℝ≥0∞} {T : ℝ}
    (hκ : ∀ (v : ℝ) (_ : v ≤ T) (F : ℝ × X → ℝ≥0∞), Measurable F →
      (∫⁻ p : Atom X, if t₀ < p.1 ∧ p.1 < v then w p.2.2 ^ (1 + θ) * F (p.1,p.2.1) else 0 ∂μ)
        ≤ κ * ∫⁻ s in Ioo t₀ v, ∫⁻ y, F (s,y) ∂σ)
    (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) (hT : q.1 ≤ T) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ^ (1 + θ) ∂P
      ≤ P univ * ⨆ K, BK ρ w t₀ g σ cs θ κ m K q := by
  have hU : Measurable fun ω : Ω => sol ρ w t₀ g (cs + cl) (m + N ω) q := by
    have h := (measurable_sol_add_kernel ρ w t₀ g hρ.measurable hw hg.measurable (cs + cl) m
      N).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  have hLk : ∀ K, Measurable fun ω : Ω => solL ρ w t₀ g cs cl m (N ω) K q
      * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ := fun K => by
    have h := (measurable_solL_kernel ρ w t₀ g hρ.measurable hw hg.measurable cs cl m N K).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h.mul (hU.pow_const θ)
  have e : ∀ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ^ (1 + θ)
      ≤ ⨆ K, solL ρ w t₀ g cs cl m (N ω) K q * sol ρ w t₀ g (cs + cl) (m + N ω) q ^ θ := by
    intro ω
    rw [← mul_rpow_self _ h0.le, ← ENNReal.iSup_mul]
    exact mul_le_mul'
      (sol_add_le_iSup_solL ρ w t₀ g hρ.measurable hw hg.measurable cs cl m (N ω) q) le_rfl
  refine (lintegral_mono e).trans ?_
  rw [lintegral_iSup hLk (monotone_nat_of_le_succ fun K ω =>
    mul_le_mul' (solL_le_succ ρ w t₀ g cs cl m (N ω) K q) le_rfl)]
  refine iSup_le fun K => ?_
  refine (lintegral_solL_mul_sol_rpow_le_spatial ρ w t₀ g hM hdom hρ hw hg cs hcl hC h0 h1 hκ m K q q hq
    le_rfl hT).trans (mul_le_mul' le_rfl ?_)
  rw [BK_succ_eq ρ w t₀ g (lam := σ) cs h0 κ m K q]
  exact le_iSup (fun K => BK ρ w t₀ g σ cs θ κ m K q) (K + 1)

theorem lintegral_sol_add_rpow_le
    (hM : MeckeAfter t₀ N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal cl) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) (m + N ω) q ^ (1 + θ) ∂P
      ≤ P univ * ⨆ K, BK ρ w t₀ g lam cs θ (∫⁻ z, w z ^ (1 + θ) ∂ν) m K q :=
  lintegral_sol_add_rpow_le_spatial ρ w t₀ g hM le_rfl hρ hw hg cs hcl hC h0 h1
    (T := q.1) (fun v _ _ hF => (lintegral_intensity (fun z => w z ^ (1 + θ)) t₀ (hw.pow_const _) hF v).le) m q hq le_rfl

end MomentMedium2

end StablePAM
