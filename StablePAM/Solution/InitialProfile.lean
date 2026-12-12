import StablePAM.Solution.KernelIdentities

/-! The cutoff solution with Borel initial data, including its value at the initial time. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [SFinite lam]
  {ρ : ℝ → X → X → ℝ≥0∞} {l : ℝ}

noncomputable def initialProfile (ρ : ℝ → X → X → ℝ≥0∞) (lam : Measure X) (l : ℝ)
    (f : X → ℝ≥0∞) (a : ℝ × X) : ℝ≥0∞ :=
  if a.1 = l then f a.2 else ∫⁻ y, kprof ρ l y a ∂lam.withDensity f

theorem isHarmonic_initialProfile (hρ : IsTransitionDensity ρ lam) {f : X → ℝ≥0∞} (hf : Measurable f) :
    IsHarmonic ρ lam l (initialProfile ρ lam l f) := by
  have hK : Measurable fun v : (ℝ × X) × X => kprof ρ l v.2 v.1 :=
    hρ.measurable.comp (by fun_prop : Measurable fun v : (ℝ × X) × X => (v.1.1-l,v.1.2,v.2))
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hf.comp measurable_snd) (hK.lintegral_prod_right' (ν := lam.withDensity f)),?_⟩
  intro s r x hls hsr
  simp only [initialProfile,ite_eq_right hls.ne',ite_eq_right (hls.trans hsr).ne']
  have h1 : Measurable fun y => ρ (r-s) x y := hρ.measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h2 : Measurable fun v : X × X => kprof ρ l v.2 (s,v.1) := hK.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hp (y : X) : Measurable fun z => kprof ρ l z (s,y) := h2.comp
    (measurable_const.prodMk measurable_id)
  simp_rw [← lintegral_const_mul _ (hp _)]
  rw [lintegral_lintegral_swap ((h1.comp measurable_fst).mul h2).aemeasurable]
  apply lintegral_congr
  intro z
  simpa only [kprof,sub_add_sub_cancel] using hρ.chapman_kolmogorov (r-s) (s-l) x z
    (sub_pos.mpr hsr) (sub_pos.mpr hls)

theorem sol_initialProfile_at_start (w : ℝ → ℝ≥0∞) (f : X → ℝ≥0∞)
    (m : Measure (Atom X)) (c : ℝ) (x : X) :
    sol ρ w l (initialProfile ρ lam l f) c m (l,x) = f x := by
  have zero (n : ℕ) (hn : n ≠ 0) :
      chain ρ w l (initialProfile ρ lam l f) m n (l,x) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [chain,link,show ∀ s : ℝ, ¬(l < s ∧ s < l) from fun s h => (lt_asymm h.1 h.2)]
  simp [sol,tsum_eq_single 0 zero,chain,initialProfile]

/-- Integrating the random kernel against f gives the cutoff solution of
`sol_mild` with initial profile f. -/
theorem sol_initialProfile_eq_kernel (hρ : IsTransitionDensity ρ lam)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {f : X → ℝ≥0∞} (hf : Measurable f)
    (m : Measure (Atom X)) [SFinite m] (c : ℝ) (q : ℝ × X) (hq : l < q.1) :
    sol ρ w l (initialProfile ρ lam l f) c m q = ∫⁻ y, f y * solK ρ w c m (l,y) q ∂lam := by
  have h := sol_from_initial_measure ρ w l (initialProfile ρ lam l f) hρ.measurable hw
    (lam.withDensity f) (fun a ha => if_neg ha.ne') c m q hq
  apply h.trans (lintegral_withDensity_eq_lintegral_mul _ hf ?_)
  simpa only [Kernel.const_apply,Function.comp_def] using
    (measurable_solK_kernel ρ w hρ.measurable hw c (Kernel.const Unit m)).comp
      (by fun_prop : Measurable fun y : X => (((l,y),q),()))
end StablePAM
