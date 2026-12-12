import StablePAM.Solution.KernelTopIdentities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Initial Dirac trace of the point-source solution, tested against bounded continuous functions. -/
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace StablePAM
variable {d : ℕ}
private abbrev Space (d : ℕ) := Fin d → ℝ

private lemma heatReal_meas (t : ℝ) (y : Space d) :
    Measurable fun x => (heat t x y).toReal :=
  (measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_toReal

private lemma heat_mass (t : ℝ) (ht : 0 < t) (y : Space d) : ∫⁻ x, heat t x y = 1 := by
  have h (x : Space d) : heat t x y = heat t y x := by
    simp only [heat_eq]
    congr 5
    apply Finset.sum_congr rfl
    intros
    ring
  simpa only [h] using (heat_lintegral_eq_one ht y)

private lemma heatReal_scaling (h : ℝ) (hh : 0 < h) (y v : Space d) :
    (heat h (√h • v + y) y).toReal = ((√h)^d)⁻¹ * (heat 1 v 0).toReal := by
  have scal (u : ℝ) : heat1 h (√h * u) = (√h)⁻¹ * heat1 1 u := by
    have e : -(√h * u)^2 / (2*h) = -u^2 / (2*1) := by
      rw [mul_pow,Real.sq_sqrt hh.le]; field_simp
    simp [heat1,Real.sqrt_mul (show 0 ≤ 2*π by positivity),e]
    ring
  simp only [heat, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => heat1_nonneg _ _),
    Pi.add_apply, Pi.smul_apply,smul_eq_mul,add_sub_cancel_right,Pi.zero_apply,sub_zero,scal,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow]
  exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => heat1_nonneg _ _))

private lemma heatReal_integral (h : ℝ) (hh : 0 < h) (y : Space d) :
    ∫ x, (heat h x y).toReal = 1 := by
  rw [integral_toReal (heatRealMeasurable h y) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),heat_mass h hh y]
  simp
where
  heatRealMeasurable (h : ℝ) (y : Space d) : AEMeasurable (fun x => heat h x y) volume :=
    (measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable

theorem tendsto_heat_test_dirac (y : Fin d → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    Tendsto (fun h => ∫ x, (heat h x y).toReal * f x) (𝓝[>] 0) (𝓝 (f y)) := by
  let g := fun v : Space d => (heat 1 v 0).toReal
  have hm := heatReal_meas (d := d) 1 0
  have hi : Integrable g := integrable_toReal_of_lintegral_ne_top
    ((measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable)
    (by rw [heat_mass 1 zero_lt_one (0 : Space d)]; simp)
  have hc : Tendsto (fun h : ℝ => ∫ v, g v * f (√h • v + y)) (𝓝[>] 0) (𝓝 (∫ v, g v * f y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => g v * ‖f‖)
    · exact .of_forall fun h => (hm.mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable
    · exact .of_forall fun _ => ae_of_all _ fun v => by
        rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) ENNReal.toReal_nonneg
    · exact hi.mul_const _
    · apply ae_of_all
      intro v
      apply tendsto_const_nhds.mul
      have hs : Tendsto (fun h : ℝ => √h • v + y) (𝓝[>] 0) (𝓝 y) := by
        have := ((Real.continuous_sqrt.smul continuous_const).add continuous_const :
          Continuous fun h : ℝ => √h • v + y).continuousAt (x := 0)
        change Tendsto (fun h : ℝ => √h • v + y) (𝓝 (0:ℝ)) (𝓝 (√(0:ℝ) • v + y)) at this
        simpa using this.mono_left nhdsWithin_le_nhds
      exact f.continuous.continuousAt.tendsto.comp hs
  rw [integral_mul_const,show ∫ v, g v = 1 from heatReal_integral 1 zero_lt_one 0,one_mul] at hc
  apply hc.congr' (eventually_mem_nhdsWithin.mono ?_)
  intro h (hh : 0 < h)
  let F := fun x : Space d => (heat h x y).toReal * f x
  have e := Measure.integral_comp_smul_of_nonneg volume (fun v : Space d => F (v+y)) (√h)
    (hR := Real.sqrt_nonneg _)
  dsimp only [F] at e
  simp_rw [heatReal_scaling h hh, mul_assoc] at e
  rw [integral_const_mul, integral_add_right_eq_self F y,Module.finrank_fin_fun,smul_eq_mul] at e
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr hh).ne')) e

attribute [local irreducible] solK sol chain heat

/-- Bounded nonnegative continuous tests of the cutoff kernel converge in first mean
to their value at the source point. The same statement covers either upper cutoff. -/
theorem solK_initial_dirac_L1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {ν : Measure ℝ} [SFinite ν]
    (hN : SatisfiesMecke N P ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod ν)))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {c : ℝ} (hc : 0 ≤ c)
    (hmass : ∫⁻ z, w z ∂ν = ENNReal.ofReal c) (s : ℝ) (y : Fin d → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun h : ℝ => ∫ ω, |(∫⁻ x, ENNReal.ofReal (f x) *
      solK heat w c (N ω) (s,y) (s+h,x)).toReal - f y| ∂P) (𝓝[>] 0) (𝓝 0) := by
  let D := fun h : ℝ => ∫ x, (heat h x y).toReal * f x
  let k := fun h : ℝ => Real.exp (-(c*h))
  have hD : Tendsto D (𝓝[>] 0) (𝓝 (f y)) := tendsto_heat_test_dirac y f
  have hk : Tendsto k (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous k := by dsimp [k]; fun_prop
    simpa [k] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun h => 2*(1-k h)*D h + |D h-f y|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hk)).mul hD).add (hD.sub_const (f y)).abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
  let H := fun x : Space d => heat h x y
  let Z := fun (ω : Ω) (x : Space d) => solK heat w c (N ω) (s,y) (s+h,x)
  let F := fun x : Space d => ENNReal.ofReal (f x)
  let U := fun ω : Ω => ∫⁻ x, F x * Z ω x
  let V := ∫⁻ x, F x * H x
  have hF : Measurable F := ENNReal.measurable_ofReal.comp f.continuous.measurable
  have hH : Measurable H := measurable_heat.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hZ : Measurable (fun p : Ω × Space d => Z p.1 p.2) :=
    (measurable_solK_kernel heat w measurable_heat hw c N).comp
      (by fun_prop : Measurable fun p : Ω × Space d => (((s,y),(s+h,p.2)),p.1))
  have hFZ := (hF.comp (measurable_snd (α := Ω))).mul hZ
  have hU : Measurable U := hFZ.lintegral_prod_right'
  have hmean (x : Space d) : ∫⁻ ω, Z ω x ∂P = H x := by
    unfold Z H solK kprof
    simpa only [add_sub_cancel_left] using
      (lintegral_sol heat w s _ hN isTransitionDensity_heat hw (isHarmonic_heat s y) hc hmass
        (s+h,x) (show s ≤ s+h by linarith))
  have hEU : ∫⁻ ω, U ω ∂P = V := by
    change (∫⁻ ω, ∫⁻ x, F x * Z ω x ∂volume ∂P) = _
    rw [lintegral_lintegral_swap hFZ.aemeasurable]
    apply lintegral_congr
    intro x
    have hz : Measurable fun ω => Z ω x := hZ.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hz,hmean]
  have hV : V < ⊤ := by
    calc V ≤ ∫⁻ x, ENNReal.ofReal ‖f‖ * H x := by
              apply lintegral_mono
              intro x
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (f.norm_coe_le_norm x))) le_rfl
         _ = ENNReal.ofReal ‖f‖ := by rw [lintegral_const_mul _ hH,heat_mass h hh y,mul_one]
         _ < ⊤ := ENNReal.ofReal_lt_top
  have hVD : V.toReal = D h := by
    have hfin (x : Space d) : H x < ⊤ := by simp [H,heat]
    have hfh : Measurable fun x => F x * H x := hF.mul hH
    rw [show V = ∫⁻ x, F x * H x from rfl,← integral_toReal hfh.aemeasurable
      (ae_of_all _ fun x => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin x))]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [F,H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf x),mul_comm]
  have hUf := ae_lt_top hU (hEU.trans_ne hV.ne)
  have hi := integrable_toReal_of_lintegral_ne_top hU.aemeasurable (hEU.trans_ne hV.ne)
  have hI : ∫ ω, (U ω).toReal ∂P = D h := (integral_toReal hU.aemeasurable hUf).trans (by rw [hEU,hVD])
  have hlo (ω : Ω) : ENNReal.ofReal (k h) * V ≤ U ω := by
    have hfh : Measurable fun x => F x * H x := hF.mul hH
    rw [show V = ∫⁻ x, F x * H x from rfl,← lintegral_const_mul _ hfh]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (k h) * (F x * H x) ≤ F x * Z ω x
    rw [mul_left_comm]
    apply mul_le_mul' le_rfl
    unfold Z solK sol
    change ENNReal.ofReal (k h) * H x ≤ ENNReal.ofReal (Real.exp (-(c*((s+h)-s)))) * _
    rw [add_sub_cancel_left]
    apply mul_le_mul' le_rfl
    simpa only [chain,kprof,add_sub_cancel_left,H] using
      (le_tsum (fun n => chain heat w s (kprof heat s y) (N ω) n (s+h,x)) 0)
  have hloR : ∀ᵐ ω ∂P, k h * D h ≤ (U ω).toReal := by
    filter_upwards [hUf] with ω hω
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,hVD,k] using
      ENNReal.toReal_mono hω.ne (hlo ω)
  have hk1 : k h ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hh.le))
  have hD0 : 0 ≤ D h := hVD ▸ ENNReal.toReal_nonneg
  calc
    (∫ ω, |(U ω).toReal-f y| ∂P) ≤ ∫ ω, (U ω).toReal + ((1-2*k h)*D h + |D h-f y|) ∂P := by
      apply integral_mono_ae ((hi.sub (integrable_const _)).abs) (hi.add (integrable_const _))
      filter_upwards [hloR] with ω hω
      apply (abs_sub_le (U ω).toReal (D h) (f y)).trans
      have han : |(U ω).toReal-D h| ≤ (U ω).toReal+(1-2*k h)*D h := by
        apply abs_le.mpr
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hD0]
      simpa only [Pi.add_apply,add_assoc] using add_le_add_left han |D h-f y|
    _ = _ := by rw [integral_add hi (integrable_const _), integral_const,hI]; simp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b : ℝ}

theorem cutoffKernel_initial_dirac_L1 (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (s : ℝ) (y : Fin d → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun h : ℝ => ∫ ω, |(∫⁻ x, ENNReal.ofReal (f x) *
      cutoffKernel α β a b (N ω) s y (s+h,x)).toReal - f y| ∂P) (𝓝[>] 0) (𝓝 0) := by
  have he (m : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) :
      solK heat (weight β a b) (mass α β a b) m (s,y) q = cutoffKernel α β a b m s y q := by
    unfold solK cutoffKernel kprof
    rfl
  simpa only [he] using
    solK_initial_dirac_L1 hN (measurable_weight β a b) (mass_nonneg hα hβ ha hab)
      (lintegral_weight hα hβ ha hab) s y f hf

theorem cutoffKernelTop_initial_dirac_L1 (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (s : ℝ) (y : Fin d → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun h : ℝ => ∫ ω, |(∫⁻ x, ENNReal.ofReal (f x) *
      cutoffKernelTop α β a (N ω) s y (s+h,x)).toReal - f y| ∂P) (𝓝[>] 0) (𝓝 0) :=
  solK_initial_dirac_L1 hN (measurable_weightTop β a) (massTop_nonneg hα hβ ha)
    (lintegral_weightTop hα hβ ha) s y f hf

end StablePAM
