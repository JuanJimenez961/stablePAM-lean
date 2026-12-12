import StablePAM.LargeMarks.LargeMarkExpansion
import StablePAM.LargeMarks.LargeMarkRecursion
import StablePAM.Solution.MildEq

/-! The contribution of an arbitrary pair of actual large atoms, simultaneously
on a configuration, to the spatial integral in Section 5. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ}

private theorem atom_value_le_lintegral {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {m : Measure E} {p : E} (hp : 1 ≤ m {p}) (f : E → ℝ≥0∞) : f p ≤ ∫⁻ z, f z ∂m := by
  calc
    f p = f p * 1 := (mul_one _).symm
    _ ≤ f p * m {p} := mul_le_mul' le_rfl hp
    _ = ∫⁻ z in {p}, f z ∂m := (lintegral_singleton f p).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem largePositiveTerm_pair {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞)
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2) (hw : Measurable w) (hg : Measurable g)
    (cs : ℝ) (m n : Measure (Atom X)) [SFinite m] [SFinite n] {p v : Atom X} {q : ℝ × X}
    (hp : 1≤n {p}) (hv : 1≤n {v}) (h₀ : 0<p.1) (h₁ : p.1<v.1) (h₂ : v.1<q.1) :
    w v.2.2 * solK ρ w cs m (v.1,v.2.1) q *
      (w p.2.2 * solK ρ w cs m (p.1,p.2.1) (v.1,v.2.1) * sol ρ w 0 g cs m (p.1,p.2.1)) ≤
      largePositiveTerm ρ w 0 g cs m n 2 q := by
  let U := largePositiveTerm ρ w 0 g cs m n
  have one : w p.2.2 * solK ρ w cs m (p.1,p.2.1) (v.1,v.2.1) * sol ρ w 0 g cs m (p.1,p.2.1) ≤ U 1 (v.1,v.2.1) := by
    rw [show U 1 (v.1,v.2.1) = _ from largePositiveTerm_succ ρ w 0 m n hρ hw g hg cs 0 _]
    apply le_trans _ (atom_value_le_lintegral hp _)
    simp only [ite_eq_left (And.intro h₀ h₁),largePositiveTerm_zero,le_refl]
  rw [show (2:ℕ) = 1+1 from rfl,largePositiveTerm_succ ρ w 0 m n hρ hw g hg cs 1 q]
  apply le_trans _ (atom_value_le_lintegral hv _)
  simpa only [ite_eq_left (And.intro (h₀.trans h₁) h₂)] using mul_le_mul' (le_refl (w v.2.2 * solK ρ w cs m (v.1,v.2.1) q)) one

/-- A deterministic pointwise lower bound at the full upper cutoff, uniform over all
atom pairs with ordered times. A singleton of mass at least one represents an actual atom. -/
theorem cutoffSolTop_two_large_atoms (α β : ℝ) {a : ℝ} (ha : a ≤ 1) (n : Measure (Atom (Fin d → ℝ))) [SFinite n]
    {p v : Atom (Fin d → ℝ)} (hp : 1≤n {p}) (hv : 1≤n {v}) (hpz : 1<p.2.2) (hvz : 1<v.2.2)
    {t : ℝ} (h₀ : 0<p.1) (h₁ : p.1<v.1) (h₂ : v.1<t) (x : Fin d → ℝ) :
    ENNReal.ofReal (Real.exp (-(massTop α β 1*t))) * (weightAll β p.2.2 * weightAll β v.2.2) *
    (cutoffSol α β a 1 n (p.1,p.2.1) * cutoffKernel α β a 1 n p.1 p.2.1 (v.1,v.2.1)) *
    cutoffKernel α β a 1 n v.1 v.2.1 (t,x) ≤ cutoffSolTop α β a n (t,x) := by
  let m := n.restrict (markSet (Ioc a 1))
  let l := n.restrict (markSet (Ioi 1))
  let w := weightAll β
  let cs := mass α β a 1
  let cl := massTop α β 1
  have H (z : Atom (Fin d → ℝ)) (hz : 1≤n {z}) (hzz : 1<z.2.2) : 1 ≤ l {z} := by
    rw [show l {z} = n ({z} ∩ markSet (Ioi 1)) from Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hzz)]
    exact hz
  have ht := largePositiveTerm_pair heat w (fun _ => 1) measurable_heat (measurable_weightAll β) measurable_const
    cs m l (q := (t,x)) (H p hp hpz) (H v hv hvz) h₀ h₁ h₂
  have hF (q : ℝ × (Fin d → ℝ)) : sol heat w 0 (fun _ => 1) cs m q = cutoffSol α β a 1 n q :=
    (sol_indicator heat w 0 (fun _ => 1) measurableSet_Ioc cs n q).symm
  have hK (r : ℝ) (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) : solK heat w cs m (r,y) q = cutoffKernel α β a 1 n r y q :=
    (sol_indicator heat w r (kprof heat r y) measurableSet_Ioc cs n q).symm
  have hc : sol heat w 0 (fun _ => 1) (cs+cl) (m+l) (t,x) = cutoffSolTop α β a n (t,x) := by
    rw [cutoffSolTop_eq_restrict,show m+l = _ from (add_comm m l).trans (restrict_markSet_Ioi_add ha n),mass_add_massTop]
  rw [← hc,sol_eq_tsum_largePositiveTerm heat w 0 (fun _ => 1) measurable_heat (measurable_weightAll β) measurable_const,sub_zero]
  have he := ht.trans (le_tsum (largePositiveTerm heat w 0 (fun _ => 1) cs m l · (t,x)) 2)
  simp only [hF,hK] at he
  change _ ≤ ENNReal.ofReal (Real.exp (-(cl*t)))*_
  apply le_trans _ (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-(cl*t))))) he)
  exact le_of_eq (by simp only [w,cl]; ac_rfl)

/-- The finite-cutoff coefficient integrated over a measurable spatial observation measure.
It includes the damping from the removed large marks. -/
noncomputable def pairCutoffCoefficient (α β a t : ℝ) (B : Measure (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ)))
    (p v : Atom (Fin d → ℝ)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(massTop α β 1*t))) *
    (cutoffSol α β a 1 n (p.1,p.2.1)*cutoffKernel α β a 1 n p.1 p.2.1 (v.1,v.2.1)) *
    ∫⁻ x, cutoffKernel α β a 1 n v.1 v.2.1 (t,x) ∂B

theorem cutoffSpatialMass_two_large_atoms (α β : ℝ) {a : ℝ} (ha : a≤1) (B : Measure (Fin d → ℝ))
    (n : Measure (Atom (Fin d → ℝ))) [SFinite n] {p v : Atom (Fin d → ℝ)}
    (hp : 1≤n {p}) (hv : 1≤n {v}) (hpz : 1<p.2.2) (hvz : 1<v.2.2)
    {t : ℝ} (h₀ : 0<p.1) (h₁ : p.1<v.1) (h₂ : v.1<t) :
    (weightAll β p.2.2 * weightAll β v.2.2)*pairCutoffCoefficient α β a t B n p v ≤
      ∫⁻ x, cutoffSolTop α β a n (t,x) ∂B := by
  have H := lintegral_mono (μ := B) (cutoffSolTop_two_large_atoms α β ha n hp hv hpz hvz h₀ h₁ h₂)
  let f : ((ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ))) → ℝ≥0∞ := fun q =>
    solK heat (weight β a 1) (mass α β a 1) n q.1 q.2
  let e : (Fin d → ℝ) → ((ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ))) := fun x => ((v.1,v.2.1),(t,x))
  have hf : Measurable f := measurable_solK heat (weight β a 1) measurable_heat (measurable_weight β a 1) (mass α β a 1) n
  have he : Measurable e := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun x : Fin d → ℝ => cutoffKernel α β a 1 n v.1 v.2.1 (t,x)) := by
    change Measurable (f ∘ e)
    exact hf.comp he
  rw [lintegral_const_mul _ hm] at H
  apply le_trans _ H
  dsimp only [pairCutoffCoefficient]
  exact le_of_eq (by ac_rfl)

end StablePAM
