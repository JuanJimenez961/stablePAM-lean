import StablePAM.Solution.Truncation

/-! Moment recursion for the position-dependent truncation of the Lévy marks. -/
open MeasureTheory ProbabilityTheory ENNReal Set
open scoped Classical
namespace StablePAM

variable {d : ℕ} {α β a r t γ L : ℝ}

/-- Spatial part of the upper bound on the truncated mark moment. -/
noncomputable def spatialLaw (x : Fin d → ℝ) (η : ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun y => ENNReal.ofReal ((1 + ‖y-x‖)^η))

instance (x : Fin d → ℝ) (η : ℝ) : SFinite (spatialLaw x η) := by
  unfold spatialLaw; infer_instance

noncomputable def spatialMarkConst (α β r L : ℝ) := α * β ^ r * L ^ (r-α) / (r-α)

/-- Integrating out the mark in the void-conditioned intensity produces a polynomial
spatial weight, uniformly in the lower cutoff. -/
theorem lintegral_trunc_mark_le (x : Fin d → ℝ) (hα : 0 < α) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (hr : α < r) (hL : 0 ≤ L) {v : ℝ} (hv : v ≤ t)
    {F : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Atom (Fin d → ℝ), if 0 < p.1 ∧ p.1 < v then weightTop β a p.2.2 ^ r * F (p.1,p.2.1)
      else 0 ∂(intensity d α).restrict (truncSet t x γ L)ᶜ) ≤
    ENNReal.ofReal (spatialMarkConst α β r L) * ∫⁻ s in Ioo 0 v, ∫⁻ y, F (s,y) ∂spatialLaw x (γ*(r-α)) := by
  let cap := fun y : Fin d → ℝ => L*(1+‖y-x‖)^γ
  let W := fun p : Atom (Fin d → ℝ) => weight β a (cap p.2.1) p.2.2 ^ r
  let C := ENNReal.ofReal (spatialMarkConst α β r L)
  let D := fun y : Fin d → ℝ => ENNReal.ofReal ((1+‖y-x‖)^(γ*(r-α)))
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hcap : Measurable cap := by dsimp [cap]; fun_prop
  have hW : Measurable W := by
    have hm : Measurable fun p : Atom (Fin d → ℝ) => p.2.2 := by fun_prop
    have hy : Measurable fun p : Atom (Fin d → ℝ) => p.2.1 := by fun_prop
    have hset : MeasurableSet {p : Atom (Fin d → ℝ) | p.2.2 ∈ Ioc a (cap p.2.1)} :=
      (measurableSet_lt measurable_const hm).inter (measurableSet_le hm (hcap.comp hy))
    exact (Measurable.ite hset (by fun_prop : Measurable fun p : Atom (Fin d → ℝ) =>
      ENNReal.ofReal (β*p.2.2)) measurable_const).pow_const r
  let H := fun p : Atom (Fin d → ℝ) => W p * F (p.1,p.2.1)
  have hH : Measurable H := hW.mul (hF.comp (by fun_prop))
  have hprod : Measurable fun p : Atom (Fin d → ℝ) => (Ioo 0 v).indicator (fun _ => H p) p.1 := by
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst) hH measurable_const
  rw [← lintegral_indicator (measurableSet_truncSet t x γ L).compl]
  have eqn (p : Atom (Fin d → ℝ)) : (truncSet t x γ L)ᶜ.indicator
      (fun p : Atom (Fin d → ℝ) => if 0 < p.1 ∧ p.1 < v then weightTop β a p.2.2 ^ r * F (p.1,p.2.1) else 0) p =
      (Ioo 0 v).indicator (fun _ => H p) p.1 := by
    by_cases hs : p.1 ∈ Ioo 0 v
    · have ht' : p.1 ∈ Ioo 0 t := ⟨hs.1,hs.2.trans_le hv⟩
      by_cases hz : p.2.2 ≤ cap p.2.1
      · have hn : p ∈ (truncSet t x γ L)ᶜ := fun h => (not_lt.mpr hz) h.2
        rw [indicator_of_mem hn,indicator_of_mem hs,ite_eq_left (show 0 < p.1 ∧ p.1 < v from hs)]
        by_cases ha' : a < p.2.2 <;> simp [H,W,weight,weightTop,mem_Ioc,ha',hz]
      · have hn : p ∉ (truncSet t x γ L)ᶜ := fun h => h ⟨ht',lt_of_not_ge hz⟩
        simp [indicator_of_notMem hn,indicator_of_mem hs,H,W,weight,mem_Ioc,hz,
          ENNReal.zero_rpow_of_pos (hα.trans hr)]
    · rw [indicator_of_notMem hs]
      by_cases hn : p ∈ (truncSet t x γ L)ᶜ <;> simp [indicator,hn,show ¬(0<p.1 ∧ p.1<v) from hs]
  rw [lintegral_congr eqn, intensity,lintegral_prod _ hprod.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioo 0 v
  · simp only [indicator_of_mem hs]
    rw [lintegral_prod _ (show Measurable (fun yz => H (s,yz)) from hH.comp measurable_prodMk_left).aemeasurable]
    have hFs : Measurable fun y => F (s,y) := hF.comp measurable_prodMk_left
    rw [spatialLaw,lintegral_withDensity_eq_lintegral_mul _ hD hFs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    change (∫⁻ z, weight β a (cap y) z^r * F (s,y) ∂levyMeasure α) ≤ C * (D y * F (s,y))
    rw [lintegral_mul_const _ ((measurable_weight _ _ _).pow_const r),← mul_assoc]
    apply mul_le_mul' _ le_rfl
    apply (lintegral_weight_rpow_le hα.le hβ ha hr).trans_eq
    have hpos : 0 ≤ 1+‖y-x‖ := by positivity
    have hC : 0 ≤ spatialMarkConst α β r L := by unfold spatialMarkConst; positivity [sub_pos.mpr hr]
    rw [show C * D y = ENNReal.ofReal (spatialMarkConst α β r L * (1+‖y-x‖)^(γ*(r-α))) from
      (ENNReal.ofReal_mul hC).symm]
    unfold spatialMarkConst cap
    rw [Real.mul_rpow hL (Real.rpow_nonneg hpos _),← Real.rpow_mul hpos]
    congr 1; ring
  · simp [indicator_of_notMem hs]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- The conditional moment is bounded by the spatial Picard series. The deterministic
recursion uses only the polynomial mark density and has no dependence on the lower cutoff. -/
theorem lintegral_void_cutoffSolTop_le_picard (hN : SatisfiesMecke N P (intensity d α))
    (x : Fin d → ℝ) (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hr : α < r) (hr2 : r < 2)
    (hL : 0 ≤ L) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (ht : q.1 ≤ t) :
    ∫⁻ ω, voidInd (truncSet t x γ L) (N ω) * cutoffSolTop α β a (N ω) q ^ r ∂P ≤
      ⨆ K, BK heat (weightTop β a) 0 (fun _ => 1) (spatialLaw x (γ*(r-α)))
        0 (r-1) (ENNReal.ofReal (spatialMarkConst α β r L)) 0 K q := by
  let G := fun ω => voidInd (truncSet t x γ L) (N ω)
  have hG : Measurable G := Measurable.ite ((N.measurable_coe (measurableSet_truncSet t x γ L))
    (measurableSet_singleton 0)) measurable_const measurable_const
  have hU := (measurable_cutoffSolTop (N := N) (α := α) (β := β) (a := a)).comp
    (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
  have hUm : Measurable (fun ω => cutoffSolTop α β a (N ω) q ^ r) := by
    simpa only [Function.comp_def] using hU.pow_const r
  have hprob : (P.withDensity G) univ ≤ 1 := by
    rw [withDensity_univ]
    apply le_trans _ (show (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂P) ≤ 1 by simp)
    apply lintegral_mono
    intro ω; dsimp [G,voidInd]; split <;> simp
  have hh := satisfiesMecke_withDensity_void hN (measurableSet_truncSet t x γ L)
  have hh' := lintegral_sol_add_rpow_le_spatial heat (weightTop β a) 0 (fun _ => 1)
    (meckeAfter_of_satisfiesMecke hh 0) Measure.restrict_le_self isTransitionDensity_heat
    (measurable_weightTop β a) (isHarmonic_one 0) 0 (massTop_nonneg hα hβ ha)
    (lintegral_weightTop hα hβ ha) (θ := r-1) (by linarith) (by linarith)
    (σ := spatialLaw x (γ*(r-α))) (κ := ENNReal.ofReal (spatialMarkConst α β r L))
    (T := t) (fun v hv F hF => by simpa only [show 1+(r-1)=r by ring] using
      (lintegral_trunc_mark_le (γ := γ) x (zero_lt_one.trans hα) hβ ha.le hr hL hv hF))
    0 q hq ht
  have he := lintegral_withDensity_eq_lintegral_mul P hG hUm
  simp only [Pi.mul_apply] at he
  change (∫⁻ ω, G ω * cutoffSolTop α β a (N ω) q ^ r ∂P) ≤ _
  rw [← he]
  apply le_trans _ ((mul_le_mul' hprob le_rfl).trans_eq (one_mul _))
  simpa only [G,cutoffSolTop,zero_add,show 1+(r-1)=r by ring] using hh'

end StablePAM
