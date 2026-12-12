import StablePAM.Comparison.ComparisonCovariance
import StablePAM.Comparison.WindowClock

/-! Fubini and estimates for the two space-time terms in the stable comparison. -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour
open WindowFubini
attribute [local irreducible] cutoffSol cutoffM compensatedM heat phi boxMeasure
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t s : ℝ}

/-- The space-time weight κ_R(s,y)^α. -/
noncomputable def comparisonWeight (d : ℕ) (α R t : ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ :=
  ((ENNReal.ofReal (R^(-(d:ℝ)/α)) * phi (boxMeasure d R) t q.1 q.2)^α).toReal

theorem measurable_comparisonWeight : Measurable (comparisonWeight d α R t) :=
  ((measurable_const.mul (phi_meas (boxMeasure d R) t)).pow_const α).ennreal_toReal

theorem comparisonWeight_nonneg (q : ℝ × (Fin d → ℝ)) : 0 ≤ comparisonWeight d α R t q :=
  ENNReal.toReal_nonneg

private theorem comparisonWeight_mass_core (hα : 1 ≤ α) (hR : 0 < R) (hs : s ∈ Ioo 0 t) :
    let K := fun y : Fin d → ℝ => (ENNReal.ofReal (R^(-(d:ℝ)/α))*phi (boxMeasure d R) t s y)^α
    (∫⁻ y, K y) ≠ ∞ := by
  dsimp only
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hα)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hα) ENNReal.ofReal_ne_top)]
  apply ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hα) ENNReal.ofReal_ne_top)
  apply LT.lt.ne
  calc
    _ ≤ ∫⁻ y : Fin d → ℝ, phi (boxMeasure d R) t s y := by
      apply lintegral_mono; intro y
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge (phi_box_le_one R hs.2 y) hα
    _ = boxMeasure d R univ := by
      have h := heatWindow_mass (d := d) R hs.2.le
      rwa [heatWindow,ite_eq_right hs.2.ne,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    _ < _ := measure_lt_top _ _

theorem lintegral_comparisonWeight (hα : 1 ≤ α) (hR : 0 < R) (hs : s ∈ Ioo 0 t) :
    (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (comparisonWeight d α R t (s,y))) =
      ENNReal.ofReal (windowClockDensity d α R t s) := by
  have ha := zero_lt_one.trans_le hα
  rw [windowClockDensity_eq_kappa ha hR hs,ENNReal.ofReal_toReal (comparisonWeight_mass_core hα hR hs)]
  apply lintegral_congr; intro y
  apply ENNReal.ofReal_toReal
  exact ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((phi_box_le_one R hs.2 y).trans_lt ENNReal.one_lt_top).ne)

theorem measurable_compensatedM_time :
    Measurable fun v : (ℝ × Ω) => compensatedM α β a b R t v.1 (N v.2) := by
  let K : Kernel (ℝ × Ω) (Atom (Fin d → ℝ)) := N.comap (Prod.snd : ℝ × Ω → Ω) measurable_snd
  let F := fun v : (ℝ × Ω) × Atom (Fin d → ℝ) => stoppedWeight α β a b R t v.1.1 (N v.1.2) v.2
  have hmem : MeasurableSet {v : (ℝ × Ω) × Atom (Fin d → ℝ) | v.2.1 ∈ Ioc 0 v.1.1} := by
    change MeasurableSet ({v : (ℝ × Ω) × Atom (Fin d → ℝ) | 0 < v.2.1} ∩ {v | v.2.1 ≤ v.1.1})
    exact (measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have hm : Measurable F := by
    have hφ := (phi_meas (boxMeasure d R) t).comp
      (by fun_prop : Measurable fun v : (ℝ × Ω) × Atom (Fin d → ℝ) => (v.2.1,v.2.2.1))
    have hu := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
      (by fun_prop : Measurable fun v : (ℝ × Ω) × Atom (Fin d → ℝ) => ((v.2.1,v.2.2.1),v.1.2))
    exact Measurable.ite hmem
      (((measurable_weight _ _ _).comp (by fun_prop)).mul (hφ.mul hu)) measurable_const
  have hn := (hm.lintegral_kernel_prod_right' (κ := K)).ennreal_toReal
  have hc := (hm.lintegral_prod_right' (ν := intensity d α)).ennreal_toReal
  unfold compensatedM
  apply Measurable.mul measurable_const
  apply Measurable.sub
  · let f := fun v : ℝ × Ω => (∫⁻ z, F (v,z) ∂K v).toReal
    change Measurable f at hn
    convert hn using 1
    funext v
    unfold f
    rw [show K v = N v.2 from rfl]
    rfl
  · exact hc

/-- The spatially weighted space-time integral with expectation on the outside. -/
noncomputable def comparisonIntegral (P : Measure Ω) (d : ℕ) (α R t : ℝ)
    (X : (ℝ × (Fin d → ℝ)) → Ω → ℝ) : ℝ :=
  ∫ ω, ∫ q, comparisonWeight d α R t q * X q ω
    ∂((volume.restrict (Ioo 0 t)).prod volume) ∂P

private theorem comparison_envelope (hd : 1 ≤ d) (hα : 1 ≤ α) (hR : 0 < R)
    {F : (ℝ × (Fin d → ℝ)) → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ}
    (hpoint : ∀ s ∈ Ioo 0 t, ∀ y, F (s,y) ≤ ENNReal.ofReal (g s)) :
    (∫⁻ q, ENNReal.ofReal (comparisonWeight d α R t q)*F q ∂((volume.restrict (Ioo 0 t)).prod volume)) ≤
    ENNReal.ofReal ((2:ℝ)^d) * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (g s) := by
  have hm := ENNReal.measurable_ofReal.comp (measurable_comparisonWeight (d := d) (α := α) (R := R) (t := t))
  rw [lintegral_prod (fun q => ENNReal.ofReal (comparisonWeight d α R t q)*F q) (hm.mul hF).aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo; intro s hs
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (comparisonWeight d α R t (s,y)) * ENNReal.ofReal (g s) :=
             lintegral_mono fun y => mul_le_mul' le_rfl (hpoint s hs y)
       _ ≤ _ := by
         rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_comparisonWeight hα hR hs]
         exact mul_le_mul' (ENNReal.ofReal_le_ofReal (windowClockDensity_bounds hd hα hR hs).2) le_rfl

set_option maxHeartbeats 700000 in
theorem comparison_integrable (hd : 1 ≤ d) (hα : 1 ≤ α) (hR : 0 < R)
    {X : (ℝ × (Fin d → ℝ)) → Ω → ℝ} (hX : Measurable (uncurry X)) {g : ℝ → ℝ}
    (hpoint : ∀ s ∈ Ioo 0 t, ∀ y, (∫⁻ ω, ‖X (s,y) ω‖ₑ ∂P) ≤ ENNReal.ofReal (g s))
    (hg : IntegrableOn g (Ioo 0 t)) :
    Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 * X v.1 v.2)
      (((volume.restrict (Ioo 0 t)).prod volume).prod P) := by
  have hm : Measurable fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 * X v.1 v.2 := (measurable_comparisonWeight.comp measurable_fst).mul hX
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ v, ‖comparisonWeight d α R t v.1 * X v.1 v.2‖ₑ ∂(((volume.restrict (Ioo 0 t)).prod volume).prod P)) < ∞
  rw [lintegral_prod (fun v : (ℝ × (Fin d → ℝ)) × Ω => ‖comparisonWeight d α R t v.1 * X v.1 v.2‖ₑ) hm.eNorm.aemeasurable]
  simp_rw [eNorm_mul,Real.eNorm_eq_ofReal (comparisonWeight_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (comparison_envelope (F := fun q => ∫⁻ ω, ‖X q ω‖ₑ ∂P) hd hα hR hX.eNorm.lintegral_prod_right' hpoint).trans_lt
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have hle (z : ℝ) : ENNReal.ofReal (g z) ≤ ‖g z‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (lintegral_mono hle).trans_lt hg.2


theorem comparisonIntegral_fubini {X : (ℝ × (Fin d → ℝ)) → Ω → ℝ}
    (hi : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 * X v.1 v.2)
      (((volume.restrict (Ioo 0 t)).prod volume).prod P)) :
    comparisonIntegral P d α R t X = ∫ s in Ioo 0 t, ∫ y, comparisonWeight d α R t (s,y) *
      ∫ ω, X (s,y) ω ∂P := by
  unfold comparisonIntegral
  rw [← integral_integral_swap hi,integral_prod _ hi.integral_prod_left]
  simp_rw [integral_const_mul]

theorem comparisonIntegral_enorm_le (hd : 1 ≤ d) (hα : 1 ≤ α) (hR : 0 < R)
    {X : (ℝ × (Fin d → ℝ)) → Ω → ℝ} (hX : Measurable (uncurry X))
    (hi : Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 * X v.1 v.2)
      (((volume.restrict (Ioo 0 t)).prod volume).prod P)) {g : ℝ → ℝ}
    (hpoint : ∀ s ∈ Ioo 0 t, ∀ y, ‖∫ ω, X (s,y) ω ∂P‖ₑ ≤ ENNReal.ofReal (g s)) :
    ‖comparisonIntegral P d α R t X‖ₑ ≤ ENNReal.ofReal ((2:ℝ)^d) * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (g s) := by
  unfold comparisonIntegral
  rw [← integral_integral_swap hi]
  simp_rw [integral_const_mul]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  simp_rw [eNorm_mul,Real.eNorm_eq_ofReal (comparisonWeight_nonneg _)]
  exact comparison_envelope hd hα hR hX.stronglyMeasurable.integral_prod_right'.measurable.eNorm hpoint

end StablePAM.SectionFour
