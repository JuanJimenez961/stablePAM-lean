/-
The mean of the solution when the configuration is split according to the marks.

Let `N` be a random configuration, `A` a set of atoms and `T` a set of marks, with no atom of
`A` having its mark in `T`.  If the atoms of `N` with marks in `T` and times after `t₀` satisfy
the Mecke equation (`MeckeOn (afterSet T t₀)`) with `∫_T w dν = cl`, then

    E[sol (cs + cl) (N|_A + N|_T)(q)] ≤ E[sol cs (N|_A)(q)]

(`lintegral_sol_restrict_add_le`).  This is `Medium.lintegral_sol_add_le` with a random first
configuration `N|_A` in place of a fixed one.  The Mecke equation on `markSet T` is stable under
the change of measure by a density that does not change when an atom with mark in `T` is added
(`MeckeOn.withDensity`); this is what replaces the independence of `N|_A` and `N|_T`.

Also: the solution with weight `1_I w` at `m` is the solution with weight `w` at the
restriction of `m` to the marks in `I` (`sol_indicator`).
-/
import StablePAM.Moments.Medium

open MeasureTheory ProbabilityTheory ENNReal Set

namespace StablePAM

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Sets of marks -/

/-- The atoms with marks in `I`. -/
def markSet (I : Set ℝ) : Set (Atom X) := {p | p.2.2 ∈ I}

lemma measurableSet_markSet {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (markSet (X := X) I) :=
  hI.preimage (measurable_snd.comp measurable_snd)

/-- The atoms with marks in `T` and times after `t₀`. -/
def afterSet (T : Set ℝ) (t₀ : ℝ) : Set (Atom X) := {p | p.2.2 ∈ T ∧ t₀ < p.1}

/-- The indicator of the atoms with marks in `T`. -/
noncomputable def markInd (T : Set ℝ) (p : Atom X) : ℝ≥0∞ :=
  (markSet T).indicator (fun _ => 1) p

omit [MeasurableSpace X] in
lemma markInd_of_mem {T : Set ℝ} {p : Atom X} (hp : p ∈ markSet (X := X) T) : markInd T p = 1 :=
  indicator_of_mem hp _

omit [MeasurableSpace X] in
lemma markInd_of_notMem {T : Set ℝ} {p : Atom X} (hp : p ∉ markSet (X := X) T) :
    markInd T p = 0 :=
  indicator_of_notMem hp _

lemma measurable_markInd {T : Set ℝ} (hT : MeasurableSet T) :
    Measurable (markInd (X := X) T) :=
  measurable_const.indicator (measurableSet_markSet hT)

lemma lintegral_restrict_markSet {T : Set ℝ} (hT : MeasurableSet T) (m : Measure (Atom X))
    (f : Atom X → ℝ≥0∞) :
    ∫⁻ p, f p ∂(m.restrict (markSet T)) = ∫⁻ p, markInd T p * f p ∂m := by
  rw [← lintegral_indicator (measurableSet_markSet hT)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ markSet (X := X) T
  · rw [indicator_of_mem hp, markInd_of_mem hp, one_mul]
  · rw [indicator_of_notMem hp, markInd_of_notMem hp, zero_mul]

lemma restrict_add_dirac_of_notMem {A : Set (Atom X)} (hA : MeasurableSet A)
    (m : Measure (Atom X)) {p : Atom X} (hp : p ∉ A) :
    (m + Measure.dirac p).restrict A = m.restrict A := by
  have h0 : (Measure.dirac p).restrict A = 0 := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hA)]
    simp [hp]
  rw [Measure.restrict_add, h0, add_zero]

lemma restrict_add_dirac_of_mem {A : Set (Atom X)} (hA : MeasurableSet A)
    (m : Measure (Atom X)) {p : Atom X} (hp : p ∈ A) :
    (m + Measure.dirac p).restrict A = m.restrict A + Measure.dirac p := by
  have h0 : (Measure.dirac p).restrict A = Measure.dirac p := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hA),
      Measure.dirac_apply' _ ht]
    by_cases hpt : p ∈ t <;> simp [hpt, hp]
  rw [Measure.restrict_add, h0]

/-! ### The Mecke equation on a set of atoms -/

/-- The Mecke equation for the functions that vanish at the atoms outside `S`. -/
structure MeckeOn (S : Set (Atom X)) (N : Kernel Ω (Atom X)) (P : Measure Ω)
    (μ : Measure (Atom X)) : Prop where
  mecke : ∀ F : Atom X → Measure (Atom X) → ℝ≥0∞, (∀ p m, p ∉ S → F p m = 0) →
    Measurable (fun u : Atom X × Ω => F u.1 (N u.2)) →
    Measurable (fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1)) →
    ∫⁻ ω, ∫⁻ p, F p (N ω) ∂(N ω) ∂P = ∫⁻ p, ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P ∂μ

variable {N : Kernel Ω (Atom X)} {P : Measure Ω} {μ : Measure (Atom X)}

lemma meckeOn_of_satisfiesMecke (h : SatisfiesMecke N P μ) (S : Set (Atom X)) :
    MeckeOn S N P μ :=
  ⟨fun F _ h1 h2 => h.mecke F h1 h2⟩

lemma MeckeOn.mono {S S' : Set (Atom X)} (h : MeckeOn S N P μ) (hS : S' ⊆ S) :
    MeckeOn S' N P μ :=
  ⟨fun F hF h1 h2 => h.mecke F (fun p m hp => hF p m fun hp' => hp (hS hp')) h1 h2⟩

/-- Change of measure by a density that does not change when an atom of `S` is added. -/
theorem MeckeOn.withDensity [IsSFiniteKernel N] {S : Set (Atom X)} (h : MeckeOn S N P μ)
    (H : Measure (Atom X) → ℝ≥0∞) (hH : Measurable fun ω => H (N ω))
    (hinv : ∀ ω p, p ∈ S → H (N ω + Measure.dirac p) = H (N ω)) :
    MeckeOn S N (P.withDensity fun ω => H (N ω)) μ := by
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
    by_cases hp : p ∈ S
    · rw [hinv ω p hp]
    · rw [hF p _ hp, mul_zero, mul_zero]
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

variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞)

/-! ### The solution with the weight `1_I w` -/

lemma chain_indicator {I : Set ℝ} (hI : MeasurableSet I) (m : Measure (Atom X)) (n : ℕ)
    (q : ℝ × X) :
    chain ρ (I.indicator w) t₀ g m n q = chain ρ w t₀ g (m.restrict (markSet I)) n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [chain]
    rw [lintegral_restrict_markSet hI]
    refine lintegral_congr fun p => ?_
    rw [ih]
    by_cases hp : p ∈ markSet (X := X) I
    · rw [markInd_of_mem hp, one_mul]
      congr 1
      unfold link
      rw [indicator_of_mem (show p.2.2 ∈ I from hp)]
    · rw [markInd_of_notMem hp, zero_mul]
      have h0 : link ρ (I.indicator w) t₀ q p = 0 := by
        unfold link
        rw [indicator_of_notMem (show p.2.2 ∉ I from hp), zero_mul, ite_self]
      rw [h0, zero_mul]

/-- The solution with weight `1_I w` is the solution with weight `w` at the configuration
restricted to the marks in `I`. -/
lemma sol_indicator {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ) (m : Measure (Atom X))
    (q : ℝ × X) :
    sol ρ (I.indicator w) t₀ g c m q = sol ρ w t₀ g c (m.restrict (markSet I)) q := by
  unfold sol
  simp_rw [chain_indicator ρ w t₀ g hI]

/-! ### Measurability, with both configurations random -/

lemma measurable_linkL_kernel (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (cs cl : ℝ) (M : Kernel Ω (Atom X)) [IsSFiniteKernel M] :
    Measurable fun u : ((ℝ × X) × Atom X) × Ω => linkL ρ w t₀ cs cl (M u.2) u.1.1 u.1.2 := by
  unfold linkL
  have hs : MeasurableSet {u : ((ℝ × X) × Atom X) × Ω | t₀ < u.1.2.1 ∧ u.1.2.1 < u.1.1.1} :=
    (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun u : ((ℝ × X) × Atom X) × Ω => u.1.2.1)).inter
    (measurableSet_lt (by fun_prop : Measurable fun u : ((ℝ × X) × Atom X) × Ω => u.1.2.1)
      (by fun_prop : Measurable fun u : ((ℝ × X) × Atom X) × Ω => u.1.1.1))
  refine Measurable.ite hs ?_ measurable_const
  have h1 := (measurable_solK_kernel ρ w hρ hw cs M).comp
    (by fun_prop : Measurable fun u : ((ℝ × X) × Atom X) × Ω =>
      (((u.1.2.1, u.1.2.2.1), u.1.1), u.2))
  have h2 : Measurable fun u : ((ℝ × X) × Atom X) × Ω =>
      ENNReal.ofReal (Real.exp (-(cl * (u.1.1.1 - u.1.2.1)))) := by fun_prop
  have h3 := hw.comp (by fun_prop : Measurable fun u : ((ℝ × X) × Atom X) × Ω => u.1.2.2.2)
  exact h3.mul (h2.mul h1)

lemma measurable_solL_kernel₂ (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) (M N' : Kernel Ω (Atom X))
    [IsSFiniteKernel M] [IsSFiniteKernel N'] (K : ℕ) :
    Measurable fun u : (ℝ × X) × Ω => solL ρ w t₀ g cs cl (M u.2) (N' u.2) K u.1 := by
  induction K with
  | zero =>
    simp only [solL]
    exact measurable_const
  | succ K ih =>
    have hf : Measurable fun v : ((ℝ × X) × Ω) × Atom X => linkL ρ w t₀ cs cl (M v.1.2) v.1.1 v.2
        * solL ρ w t₀ g cs cl (M v.1.2) (N' v.1.2) K (v.2.1, v.2.2.1) := by
      have h1 := (measurable_linkL_kernel ρ w t₀ hρ hw cs cl M).comp
        (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => ((v.1.1, v.2), v.1.2))
      have h2 := ih.comp
        (by fun_prop : Measurable fun v : ((ℝ × X) × Ω) × Atom X => ((v.2.1, v.2.2.1), v.1.2))
      exact h1.mul h2
    have h3 := Measurable.lintegral_kernel_prod_right' (κ := N'.comap Prod.snd measurable_snd) hf
    have h4 : Measurable fun u : (ℝ × X) × Ω =>
        ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - t₀)))) * sol ρ w t₀ g cs (M u.2) u.1 :=
      (by fun_prop : Measurable fun u : (ℝ × X) × Ω =>
        ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - t₀))))).mul
        (measurable_sol_kernel ρ w t₀ g hρ hw hg cs M)
    have h3' : Measurable fun u : (ℝ × X) × Ω => ∫⁻ p, linkL ρ w t₀ cs cl (M u.2) u.1 p
        * solL ρ w t₀ g cs cl (M u.2) (N' u.2) K (p.1, p.2.1) ∂(N' u.2) := by
      simpa only [Kernel.comap_apply] using h3
    have e : (fun u : (ℝ × X) × Ω => solL ρ w t₀ g cs cl (M u.2) (N' u.2) (K + 1) u.1)
        = fun u => ENNReal.ofReal (Real.exp (-(cl * (u.1.1 - t₀)))) * sol ρ w t₀ g cs (M u.2) u.1
          + ∫⁻ p, linkL ρ w t₀ cs cl (M u.2) u.1 p
            * solL ρ w t₀ g cs cl (M u.2) (N' u.2) K (p.1, p.2.1) ∂(N' u.2) := rfl
    rw [e]
    exact h4.add h3'

variable {lam : Measure X} {ν : Measure ℝ}

/-! ### The deterministic step -/

/-- `∫ 1_T(z) linkL_m(q, (s,y,z)) u_m(s,y) ds dy ν(dz) ≤ (1 - e^{-cl (t - t₀)}) u_m(q)` if
`∫_T w dν = cl`. -/
lemma lintegral_linkL_mul_sol_le [SFinite lam] [SFinite ν] (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ) {cl : ℝ} (hcl : 0 ≤ cl)
    {T : Set ℝ} (hT : MeasurableSet T) (hC : ∫⁻ z in T, w z ∂ν = ENNReal.ofReal cl)
    (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : t₀ ≤ q.1) :
    ∫⁻ p, markInd T p * (linkL ρ w t₀ cs cl m q p * sol ρ w t₀ g cs m (p.1, p.2.1))
        ∂((volume : Measure ℝ).prod (lam.prod ν))
      ≤ ENNReal.ofReal (1 - Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs m q := by
  have hu := measurable_sol ρ w t₀ g hρ.measurable hw hg.measurable cs m
  have hZ := measurable_solK ρ w hρ.measurable hw cs m
  have e : ∀ p : Atom X,
      markInd T p * (linkL ρ w t₀ cs cl m q p * sol ρ w t₀ g cs m (p.1, p.2.1))
      = if t₀ < p.1 ∧ p.1 < q.1 then T.indicator w p.2.2
          * (ENNReal.ofReal (Real.exp (-(cl * (q.1 - p.1))))
            * (solK ρ w cs m (p.1, p.2.1) q * sol ρ w t₀ g cs m (p.1, p.2.1)))
        else 0 := by
    intro p
    unfold linkL
    by_cases hp : t₀ < p.1 ∧ p.1 < q.1
    · rw [ite_eq_left hp, ite_eq_left hp]
      by_cases hpT : p ∈ markSet (X := X) T
      · rw [markInd_of_mem hpT, indicator_of_mem (show p.2.2 ∈ T from hpT)]
        ring
      · rw [markInd_of_notMem hpT, indicator_of_notMem (show p.2.2 ∉ T from hpT), zero_mul,
          zero_mul]
    · rw [ite_eq_right hp, ite_eq_right hp, zero_mul, mul_zero]
  have hG : Measurable fun z : ℝ × X => ENNReal.ofReal (Real.exp (-(cl * (q.1 - z.1))))
      * (solK ρ w cs m z q * sol ρ w t₀ g cs m z) := by
    have h1 := hZ.comp (by fun_prop : Measurable fun z : ℝ × X => (z, q))
    have h2 : Measurable fun z : ℝ × X =>
        ENNReal.ofReal (Real.exp (-(cl * (q.1 - z.1)))) := by fun_prop
    exact h2.mul (h1.mul hu)
  rw [lintegral_congr e, lintegral_intensity (T.indicator w) t₀ (hw.indicator hT) hG q.1,
    lintegral_indicator hT, hC]
  have hs_le : ∀ s ∈ Ioo t₀ q.1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(cl * (q.1 - s))))
        * (solK ρ w cs m (s, y) q * sol ρ w t₀ g cs m (s, y)) ∂lam
      ≤ ENNReal.ofReal (Real.exp (-(cl * (q.1 - s)))) * sol ρ w t₀ g cs m q := by
    intro s hs
    have hmy : Measurable fun y : X => solK ρ w cs m (s, y) q * sol ρ w t₀ g cs m (s, y) := by
      have h1 := hZ.comp (by fun_prop : Measurable fun y : X => ((s, y), q))
      have h2 := hu.comp (by fun_prop : Measurable fun y : X => (s, y))
      exact h1.mul h2
    rw [lintegral_const_mul _ hmy]
    exact mul_le_mul' le_rfl (lintegral_solK_mul_sol_le ρ w t₀ g hρ hw hg cs m hs.1 q hs.2)
  have hE : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(cl * (q.1 - s)))) := by
    fun_prop
  refine (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo hs_le)).trans (le_of_eq ?_)
  rw [lintegral_mul_const _ hE, ← mul_assoc, lintegral_Ioo_exp_sub hcl hq]

/-! ### The mean, with a random first configuration -/

section Mean

variable [SFinite lam] [SFinite ν] [MeasurableSingletonClass X] [IsSFiniteKernel N]

omit [MeasurableSingletonClass X] in
lemma measurable_solL_restrict (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (cs cl : ℝ) {A B : Set (Atom X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (K : ℕ) :
    Measurable fun u : (ℝ × X) × Ω =>
      solL ρ w t₀ g cs cl ((N u.2).restrict A) ((N u.2).restrict B) K u.1 := by
  have h := measurable_solL_kernel₂ ρ w t₀ g hρ hw hg cs cl (N.restrict hA) (N.restrict hB) K
  simp only [Kernel.restrict_apply] at h
  exact h

omit [MeasurableSingletonClass X] in
lemma measurable_linkL_restrict (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (cs cl : ℝ) {A : Set (Atom X)} (hA : MeasurableSet A) :
    Measurable fun u : ((ℝ × X) × Atom X) × Ω =>
      linkL ρ w t₀ cs cl ((N u.2).restrict A) u.1.1 u.1.2 := by
  have h := measurable_linkL_kernel ρ w t₀ hρ hw cs cl (N.restrict hA)
  simp only [Kernel.restrict_apply] at h
  exact h

omit [MeasurableSingletonClass X] in
lemma measurable_sol_restrict (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ) {A : Set (Atom X)} (hA : MeasurableSet A) :
    Measurable fun u : (ℝ × X) × Ω => sol ρ w t₀ g c ((N u.2).restrict A) u.1 := by
  have h := measurable_sol_kernel ρ w t₀ g hρ hw hg c (N.restrict hA)
  simp only [Kernel.restrict_apply] at h
  exact h

lemma lintegral_solL_restrict_le {A : Set (Atom X)} (hA : MeasurableSet A) {T : Set ℝ}
    (hT : MeasurableSet T) (hAT : ∀ p ∈ A, p.2.2 ∉ T) (hρ : IsTransitionDensity ρ lam)
    (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ) {cl : ℝ} (hcl : 0 ≤ cl)
    (hC : ∫⁻ z in T, w z ∂ν = ENNReal.ofReal cl) (K : ℕ) :
    ∀ (P : Measure Ω) [SFinite P],
      MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)) →
      ∀ q : ℝ × X, t₀ ≤ q.1 →
      ∫⁻ ω, solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q ∂P
        ≤ ∫⁻ ω, sol ρ w t₀ g cs ((N ω).restrict A) q ∂P := by
  have hS : MeasurableSet (markSet (X := X) T) := measurableSet_markSet hT
  induction K with
  | zero =>
    intro P _ _ q _
    simp [solL]
  | succ K ih =>
    intro P _ hM q hq
    have hLk := measurable_solL_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs cl
      hA hS K
    have hlk := measurable_linkL_restrict (N := N) ρ w t₀ hρ.measurable hw cs cl hA
    have hsol := measurable_sol_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs hA
    -- the test function of the Mecke equation
    obtain ⟨F, hFdef⟩ : ∃ F : Atom X → Measure (Atom X) → ℝ≥0∞, F = fun p n =>
        markInd T p * (linkL ρ w t₀ cs cl (n.restrict A) q p
          * solL ρ w t₀ g cs cl (n.restrict A) (n.restrict (markSet T)) K (p.1, p.2.1)) :=
      ⟨_, rfl⟩
    have hF0 : ∀ p m, p ∉ afterSet (X := X) T t₀ → F p m = 0 := fun p m hp => by
      rw [hFdef]
      simp only []
      by_cases hpT : p ∈ markSet (X := X) T
      · have hlink : linkL ρ w t₀ cs cl (m.restrict A) q p = 0 :=
          ite_eq_right fun hc => hp ⟨hpT, hc.1⟩
        rw [hlink, zero_mul, mul_zero]
      · rw [markInd_of_notMem hpT, zero_mul]
    have hlq : Measurable fun u : Atom X × Ω => linkL ρ w t₀ cs cl ((N u.2).restrict A) q u.1 := by
      have h := hlk.comp (by fun_prop : Measurable fun u : Atom X × Ω => ((q, u.1), u.2))
      exact h
    have hF1 : Measurable fun u : Atom X × Ω => F u.1 (N u.2) := by
      have h2 := hLk.comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
      have h3 : Measurable fun u : Atom X × Ω => markInd T u.1
          * (linkL ρ w t₀ cs cl ((N u.2).restrict A) q u.1
            * solL ρ w t₀ g cs cl ((N u.2).restrict A) ((N u.2).restrict (markSet T)) K
              (u.1.1, u.1.2.1)) :=
        ((measurable_markInd hT).comp measurable_fst).mul (hlq.mul h2)
      rw [hFdef]
      exact h3
    have hpt : ∀ (p : Atom X) (ω : Ω), F p (N ω + Measure.dirac p) = F p (N ω) := by
      intro p ω
      rw [hFdef]
      simp only []
      by_cases hp : p ∈ markSet (X := X) T
      · rw [restrict_add_dirac_of_notMem hA _ (fun h => hAT p h hp),
          restrict_add_dirac_of_mem hS _ hp,
          solL_add_dirac ρ w t₀ g cs cl _ _ p K (p.1, p.2.1) le_rfl]
      · rw [markInd_of_notMem hp, zero_mul, zero_mul]
    have hF2 : Measurable fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1) := by
      have : (fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1))
          = fun u => F u.1 (N u.2) := funext fun u => hpt u.1 u.2
      rw [this]
      exact hF1
    have e : ∀ ω, solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) (K + 1) q
        = ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs ((N ω).restrict A) q
          + ∫⁻ p, F p (N ω) ∂(N ω) := by
      intro ω
      rw [hFdef]
      simp only [solL]
      rw [lintegral_restrict_markSet hT]
    have hsq : Measurable fun ω : Ω => sol ρ w t₀ g cs ((N ω).restrict A) q := by
      have h := hsol.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
      exact h
    have hEs : Measurable fun ω : Ω => ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
        * sol ρ w t₀ g cs ((N ω).restrict A) q := hsq.const_mul _
    rw [lintegral_congr e, lintegral_add_left hEs, hM.mecke F hF0 hF1 hF2]
    -- the bound at a fixed atom `p`, by the induction hypothesis under a new measure
    have hb : ∀ p : Atom X, ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P
        ≤ ∫⁻ ω, markInd T p * (linkL ρ w t₀ cs cl ((N ω).restrict A) q p
            * sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1)) ∂P := by
      intro p
      rw [lintegral_congr (hpt p), hFdef]
      simp only []
      have hHm : Measurable fun ω : Ω => linkL ρ w t₀ cs cl ((N ω).restrict A) q p := by
        have h := hlk.comp
          (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((q, p), ω))
        exact h
      have hLω : Measurable fun ω : Ω => solL ρ w t₀ g cs cl ((N ω).restrict A)
          ((N ω).restrict (markSet T)) K (p.1, p.2.1) := by
        have h := hLk.comp
          (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((p.1, p.2.1), ω))
        exact h
      have hsω : Measurable fun ω : Ω => sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1) := by
        have h := hsol.comp
          (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((p.1, p.2.1), ω))
        exact h
      have hmL : Measurable fun ω : Ω => linkL ρ w t₀ cs cl ((N ω).restrict A) q p
          * solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K
            (p.1, p.2.1) := hHm.mul hLω
      have hms : Measurable fun ω : Ω => linkL ρ w t₀ cs cl ((N ω).restrict A) q p
          * sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1) := hHm.mul hsω
      rw [lintegral_const_mul _ hmL, lintegral_const_mul _ hms]
      refine mul_le_mul' le_rfl ?_
      by_cases hp : t₀ < p.1 ∧ p.1 < q.1
      · have hMw := hM.withDensity (fun n => linkL ρ w t₀ cs cl (n.restrict A) q p) hHm
          (fun ω p' hp' => by
            rw [restrict_add_dirac_of_notMem hA _ (fun h => hAT p' h hp'.1)])
        have h := ih _ hMw (p.1, p.2.1) hp.1.le
        rw [lintegral_withDensity_eq_lintegral_mul _ hHm hLω,
          lintegral_withDensity_eq_lintegral_mul _ hHm hsω] at h
        exact h
      · have h0 : ∀ m : Measure (Atom X), linkL ρ w t₀ cs cl m q p = 0 := fun m =>
          ite_eq_right hp
        simp [h0]
    refine (add_le_add le_rfl (lintegral_mono hb)).trans ?_
    -- exchange the integrals and use the deterministic step
    have hjoint : Measurable fun u : Atom X × Ω => markInd T u.1
        * (linkL ρ w t₀ cs cl ((N u.2).restrict A) q u.1
          * sol ρ w t₀ g cs ((N u.2).restrict A) (u.1.1, u.1.2.1)) := by
      have h2 := hsol.comp
        (by fun_prop : Measurable fun u : Atom X × Ω => ((u.1.1, u.1.2.1), u.2))
      exact ((measurable_markInd hT).comp measurable_fst).mul (hlq.mul h2)
    have hsw : ∫⁻ p, ∫⁻ ω, markInd T p * (linkL ρ w t₀ cs cl ((N ω).restrict A) q p
          * sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1)) ∂P
          ∂((volume : Measure ℝ).prod (lam.prod ν))
        = ∫⁻ ω, ∫⁻ p, markInd T p * (linkL ρ w t₀ cs cl ((N ω).restrict A) q p
          * sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1))
          ∂((volume : Measure ℝ).prod (lam.prod ν)) ∂P :=
      lintegral_lintegral_swap (f := fun (p : Atom X) (ω : Ω) =>
        markInd T p * (linkL ρ w t₀ cs cl ((N ω).restrict A) q p
          * sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1))) hjoint.aemeasurable
    rw [hsw, ← lintegral_add_left hEs]
    refine lintegral_mono fun ω => ?_
    have hdet := lintegral_linkL_mul_sol_le ρ w t₀ g hρ hw hg cs hcl hT hC ((N ω).restrict A) q hq
    have hx : Real.exp (-(cl * (q.1 - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hcl (sub_nonneg.mpr hq)))
    have hone : ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀))))
        + ENNReal.ofReal (1 - Real.exp (-(cl * (q.1 - t₀)))) = 1 := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hx)]
      simp
    calc ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs ((N ω).restrict A) q
          + ∫⁻ p, markInd T p * (linkL ρ w t₀ cs cl ((N ω).restrict A) q p
            * sol ρ w t₀ g cs ((N ω).restrict A) (p.1, p.2.1))
            ∂((volume : Measure ℝ).prod (lam.prod ν))
        ≤ ENNReal.ofReal (Real.exp (-(cl * (q.1 - t₀)))) * sol ρ w t₀ g cs ((N ω).restrict A) q
          + ENNReal.ofReal (1 - Real.exp (-(cl * (q.1 - t₀))))
            * sol ρ w t₀ g cs ((N ω).restrict A) q := add_le_add le_rfl hdet
      _ = sol ρ w t₀ g cs ((N ω).restrict A) q := by rw [← add_mul, hone, one_mul]

/-- **Mean, with a random first configuration.**  Let no atom of `A` have its mark in `T`.  If
the atoms of `N` with marks in `T` and times after `t₀` satisfy the Mecke equation under `P`,
with intensity
`ds lam(dy) ν(dz)` and `∫_T w dν = cl`, then
`E[sol (cs + cl) (N|_A + N|_T)(q)] ≤ E[sol cs (N|_A)(q)]`. -/
theorem lintegral_sol_restrict_add_le [SFinite P] {A : Set (Atom X)} (hA : MeasurableSet A)
    {T : Set ℝ} (hT : MeasurableSet T) (hAT : ∀ p ∈ A, p.2.2 ∉ T)
    (hM : MeckeOn (afterSet T t₀) N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam t₀ g) (cs : ℝ)
    {cl : ℝ} (hcl : 0 ≤ cl) (hC : ∫⁻ z in T, w z ∂ν = ENNReal.ofReal cl) (q : ℝ × X)
    (hq : t₀ ≤ q.1) :
    ∫⁻ ω, sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ∂P
      ≤ ∫⁻ ω, sol ρ w t₀ g cs ((N ω).restrict A) q ∂P := by
  have hS : MeasurableSet (markSet (X := X) T) := measurableSet_markSet hT
  have hLk : ∀ K, Measurable fun ω : Ω =>
      solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q := fun K => by
    have h := (measurable_solL_restrict (N := N) ρ w t₀ g hρ.measurable hw hg.measurable cs cl
      hA hS K).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
    exact h
  calc ∫⁻ ω, sol ρ w t₀ g (cs + cl) ((N ω).restrict A + (N ω).restrict (markSet T)) q ∂P
      ≤ ∫⁻ ω, ⨆ K, solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q ∂P :=
        lintegral_mono fun ω =>
          sol_add_le_iSup_solL ρ w t₀ g hρ.measurable hw hg.measurable cs cl _ _ q
    _ = ⨆ K, ∫⁻ ω, solL ρ w t₀ g cs cl ((N ω).restrict A) ((N ω).restrict (markSet T)) K q
          ∂P :=
        lintegral_iSup hLk (monotone_nat_of_le_succ fun K ω =>
          solL_le_succ ρ w t₀ g cs cl _ _ K q)
    _ ≤ _ := iSup_le fun K =>
        lintegral_solL_restrict_le ρ w t₀ g hA hT hAT hρ hw hg cs hcl hC K P hM q hq

end Mean

end StablePAM

#print axioms StablePAM.MeckeOn.withDensity
#print axioms StablePAM.sol_indicator
#print axioms StablePAM.lintegral_sol_restrict_add_le
