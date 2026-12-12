import StablePAM.Solution.MildLocalized

/-! Kernel composition and propagation at fixed deterministic times, and the
low-order moment bound for the limiting solution. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- The Jensen part of Theorem 2.4, uniform in the spatial point. -/
theorem solLimit_moment_le_one (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, ENNReal.ofReal (solLimit N α β P q ω)^r ∂P ≤ 1 := by
  obtain ⟨_,hi,hn,hm⟩ := tendsto_cutoffSolTop hM hα hα2 hd hβ q hq
  let U := fun ω => ENNReal.ofReal (uStar α β (N ω) q)
  have hU : Measurable U := ENNReal.measurable_ofReal.comp ((measurable_uStar α β).comp
    (measurable_const.prodMk N.measurable))
  have he := ae_uStar_eq (β := β) hM hα hβ hq
  have hmean : ∫⁻ ω, U ω ∂P = 1 := by
    have he' : U =ᵐ[P] fun ω => ENNReal.ofReal (solLimit N α β P q ω) := by
      filter_upwards [he] with ω h using congrArg ENNReal.ofReal h
    rw [lintegral_congr_ae he',← ofReal_integral_eq_lintegral_ofReal hi hn,hm,ENNReal.ofReal_one]
  calc
    _ = ∫⁻ ω, U ω^r ∂P := by
      apply lintegral_congr_ae
      filter_upwards [he] with ω h using congrArg (fun x : ℝ => ENNReal.ofReal x ^ r) h.symm
    _ ≤ 1 := by
      rcases hr1.eq_or_lt with rfl | h
      · simpa using hmean.le
      · simpa [hmean] using lintegral_rpow_le_rpow_lintegral (μ := P) hU hr h

section Kernel
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  {lam : Measure X} [SFinite lam] {ν : Measure ℝ} [SFinite ν]
  {M : Kernel Ω (Atom X)} [IsSFiniteKernel M]
  (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (l : ℝ) (g : ℝ × X → ℝ≥0∞)

/-- The comparison for a deterministic configuration is an equality a.s. under
Mecke, since the two ordered nonnegative fields have the same finite mean. -/
theorem ae_sol_propagation (hM : SatisfiesMecke M P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam l g)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) {s : ℝ} (hs : l < s)
    (q : ℝ × X) (ht : s < q.1) (hf : g q ≠ ∞) :
    ∀ᵐ ω ∂P, sol ρ w l g c (M ω) q =
      ∫⁻ y, sol ρ w l g c (M ω) (s,y) * solK ρ w c (M ω) (s,y) q ∂lam := by
  let U := fun (m : Measure (Atom X)) => sol ρ w l g c m
  let Z := fun (m : Measure (Atom X)) y => solK ρ w c m (s,y) q
  have hU := measurable_sol_kernel ρ w l g hρ.measurable hw hg.measurable c M
  have hmap : Measurable (fun v : X × Ω => ((s,v.1),v.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hmap' : Measurable (fun v : X × Ω => (((s,v.1),q),v.2)) :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have h1 := hU.comp hmap
  have h2 := (measurable_solK_kernel ρ w hρ.measurable hw c M).comp hmap'
  have hu : Measurable (fun v : X × Ω => U (M v.2) (s,v.1)) := h1
  have hz : Measurable (fun v : X × Ω => Z (M v.2) v.1) := h2
  have hmean := lintegral_sol ρ w l g hM hρ hw hg hc hm q (hs.trans ht).le
  have hprod (y : X) : ∫⁻ ω, U (M ω) (s,y) * Z (M ω) y ∂P = g (s,y) * ρ (q.1-s) q.2 y := by
    have hmU := hu.comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (y,ω)))
    have hfU : Measurable (fun ω => U (M ω) (s,y)) := hmU
    have hinv (ω : Ω) (p : Atom X) (hp : s < p.1) : U (M ω + Measure.dirac p) (s,y) = U (M ω) (s,y) :=
      sol_add_dirac ρ w l g c (M ω) p (s,y) hp.le
    have h := lintegral_mul_sol ρ w s (kprof ρ s y) hM hρ hw (isHarmonic_kprof ρ hρ s y) hc hm
      (fun m => U m (s,y)) hfU hinv q ht.le
    rw [show (∫⁻ ω, U (M ω) (s,y) ∂P) = g (s,y) from lintegral_sol ρ w l g hM hρ hw hg hc hm _ hs.le] at h
    exact h
  have hi : ∫⁻ ω, ∫⁻ y, U (M ω) (s,y) * Z (M ω) y ∂lam ∂P = g q := by
    have hh := (hu.mul hz).comp (measurable_swap : Measurable (Prod.swap : Ω × X → X × Ω))
    have hh' : Measurable (fun v : Ω × X => U (M v.1) (s,v.2) * Z (M v.1) v.2) := hh
    rw [lintegral_lintegral_swap hh'.aemeasurable]
    simp_rw [hprod,mul_comm (g (s,_))]
    exact hg.lintegral_eq s q.1 q.2 hs ht
  refine Filter.EventuallyEq.symm (ae_eq_of_ae_le_of_lintegral_le (f := fun ω =>
    ∫⁻ y, U (M ω) (s,y) * Z (M ω) y ∂lam) (g := fun ω => U (M ω) q) ?_
    (hi.trans_ne hf) ?_ (le_of_eq (hmean.trans hi.symm)))
  · apply ae_of_all
    intro ω
    simpa only [mul_comm] using lintegral_solK_mul_sol_le ρ w l g hρ hw hg c (M ω) hs q ht
  · have hv := hU.comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
    exact hv.aemeasurable

omit [MeasurableSingletonClass X] in
/-- Superposition of point sources for an arbitrary s-finite initial measure.
Only the propagated initial profile at strictly positive elapsed time enters the chains. -/
theorem sol_from_initial_measure (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (initial : Measure X) [SFinite initial]
    (hg : ∀ a : ℝ × X, l < a.1 → g a = ∫⁻ y, kprof ρ l y a ∂initial)
    (c : ℝ) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : l < q.1) :
    sol ρ w l g c m q = ∫⁻ y, solK ρ w c m (l,y) q ∂initial := by
  have hK (n : ℕ) : Measurable fun v : X × (ℝ × X) => chain ρ w l (kprof ρ l v.1) m n v.2 := by
    have h := (measurable_chainK_kernel ρ w hρ hw (Kernel.const Unit m) n).comp
      (by fun_prop : Measurable fun v : X × (ℝ × X) => (((l,v.1),v.2),()))
    simpa only [Kernel.const_apply,Function.comp_def] using h
  have he (n : ℕ) (a : ℝ × X) (ha : l < a.1) :
      (∫⁻ y, chain ρ w l (kprof ρ l y) m n a ∂initial) = chain ρ w l g m n a := by
    induction n generalizing a with
    | zero => exact (hg a ha).symm
    | succ n ih =>
      simp only [chain]
      have hl := (measurable_link ρ w l hρ hw).comp
        (measurable_const.prodMk measurable_id : Measurable fun p : Atom X => (a,p))
      have hxy := (hK n).comp (by fun_prop : Measurable fun v : X × Atom X => (v.1,(v.2.1,v.2.2.1)))
      rw [lintegral_lintegral_swap ((hl.comp measurable_snd).mul hxy).aemeasurable]
      apply lintegral_congr; intro p
      have hme : Measurable (fun y => chain ρ w l (kprof ρ l y) m n (p.1,p.2.1)) :=
        (hK n).comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hme]
      by_cases h : l < p.1 ∧ p.1 < a.1
      · rw [ih _ h.1]
      · simp [link,h]
  unfold solK sol
  have hm (n : ℕ) : Measurable (fun y => chain ρ w l (kprof ρ l y) m n q) :=
    (hK n).comp (measurable_id.prodMk measurable_const)
  change _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * (q.1 - l)))) *
    (∑' n, chain ρ w l (kprof ρ l y) m n q) ∂initial
  have hsum : Measurable (fun y => ∑' n, chain ρ w l (kprof ρ l y) m n q) := Measurable.tsum hm
  rw [lintegral_const_mul _ hsum,lintegral_tsum (fun n => (hm n).aemeasurable)]
  simp only [he _ q hq]

omit [MeasurableSingletonClass X] in
/-- Integrating the point-source series over its starting point gives the flat
initial condition, even before taking a probability law on configurations. -/
theorem sol_from_kernel (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (c : ℝ) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : l < q.1) :
    sol ρ w l (fun _ => 1) c m q = ∫⁻ y, solK ρ w c m (l,y) q ∂lam := by
  exact sol_from_initial_measure ρ w l _ hρ.measurable hw lam
    (fun a ha => (hρ.lintegral_eq_one _ _ (sub_pos.mpr ha)).symm) c m q hq

attribute [local irreducible] solK sol

omit [MeasurableSingletonClass X] in
/-- The kernel representation for nonnegative Borel initial data, including all
bounded nonnegative Borel profiles. -/
theorem sol_from_kernel_density (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (f : X → ℝ≥0∞) (hf : Measurable f)
    (c : ℝ) (m : Measure (Atom X)) [SFinite m] (q : ℝ × X) (hq : l < q.1) :
    sol ρ w l (fun a => ∫⁻ y, f y * kprof ρ l y a ∂lam) c m q =
      ∫⁻ y, f y * solK ρ w c m (l,y) q ∂lam := by
  have hk (v : ℝ × X) : Measurable fun y => kprof ρ l y v :=
    hρ.comp (by fun_prop : Measurable fun y : X => (v.1-l,v.2,y))
  have hZ : Measurable fun y => solK ρ w c m (l,y) q := by
    simpa only [Kernel.const_apply,Function.comp_def] using (measurable_solK_kernel ρ w hρ hw c (Kernel.const Unit m)).comp
      (by fun_prop : Measurable fun y : X => (((l,y),q),()))
  exact (sol_from_initial_measure ρ w l (fun a => ∫⁻ y, f y * kprof ρ l y a ∂lam) hρ hw
    (lam.withDensity f) (fun a _ => (lintegral_withDensity_eq_lintegral_mul _ hf (hk a)).symm)
    c m q hq).trans (lintegral_withDensity_eq_lintegral_mul _ hf hZ)

end Kernel

/-- The flat cut-off field is the spatial integral of the point-source kernel. -/
theorem cutoffSol_from_kernel (α β a b : ℝ) (m : Measure (Atom (Fin d → ℝ))) [SFinite m]
    (q : ℝ × (Fin d → ℝ)) (hq : 0 < q.1) :
    cutoffSol α β a b m q = ∫⁻ y, cutoffKernel α β a b m 0 y q :=
  sol_from_kernel heat (weight β a b) 0 isTransitionDensity_heat (measurable_weight _ _ _) _ m q hq

/-- Equation (2.13), for every fixed splitting time and pair of endpoints. -/
theorem ae_cutoffKernel_composition (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {a b l s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : l < s)
    (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : s < q.1) :
    ∀ᵐ ω ∂P, cutoffKernel α β a b (N ω) l y q =
      ∫⁻ v, cutoffKernel α β a b (N ω) l y (s,v) * cutoffKernel α β a b (N ω) s v q :=
  ae_sol_propagation heat (weight β a b) l _ hN isTransitionDensity_heat (measurable_weight _ _ _)
    (isHarmonic_heat l y) (mass_nonneg hα hβ ha hab) (lintegral_weight hα hβ ha hab) hs q hq
    ENNReal.ofReal_ne_top

/-- Equation (2.14) with flat initial data, including the initial splitting time. -/
theorem ae_cutoffSol_propagation (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s)
    (q : ℝ × (Fin d → ℝ)) (hq : s < q.1) :
    ∀ᵐ ω ∂P, cutoffSol α β a b (N ω) q =
      ∫⁻ v, cutoffSol α β a b (N ω) (s,v) * cutoffKernel α β a b (N ω) s v q := by
  rcases hs.eq_or_lt with rfl | h
  · apply ae_of_all
    intro ω
    rw [cutoffSol_from_kernel α β a b (N ω) q hq]
    apply lintegral_congr
    intro v
    have hz : cutoffSol α β a b (N ω) (0,v) = 1 := by
      unfold cutoffSol sol
      simp only [sub_self,mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
      rw [tsum_eq_single 0]
      · rfl
      · intro n hn
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [chain,link,show ∀ u : ℝ, ¬ (0 < u ∧ u < 0) from fun u h => (lt_asymm h.1 h.2)]
    rw [hz,one_mul]
  · exact ae_sol_propagation heat (weight β a b) 0 _ hN isTransitionDensity_heat
      (measurable_weight _ _ _) (isHarmonic_one 0) (mass_nonneg hα hβ ha hab)
      (lintegral_weight hα hβ ha hab) h q hq ENNReal.one_ne_top

end StablePAM
