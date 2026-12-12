import StablePAM.Windows.WindowCutoffRemoval

/-! The uncentered full spatial mean and monotonicity of its unnormalized mass. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace StablePAM
open WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β R t : ℝ}

noncomputable def spatialMean (α β R t : ℝ) (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  ((2*R)^d)⁻¹*∫ x, uStar α β n (t,x) ∂boxMeasure d R

theorem measurable_spatialMean : Measurable (fun ω => spatialMean α β R t (N ω)) := by
  have h := (measurable_uStar α β (d := d)).comp
    (by exact ((measurable_const.prodMk measurable_snd).prodMk (N.measurable.comp measurable_fst)) :
      Measurable fun v : Ω × (Fin d → ℝ) => ((t,v.2),N v.1))
  exact measurable_const.mul h.stronglyMeasurable.integral_prod_right'.measurable

theorem spatial_field_integrable (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) (R : ℝ) :
    Integrable (fun v : (Fin d → ℝ) × Ω => uStar α β (N v.2) (t,v.1)) ((boxMeasure d R).prod P) := by
  have h := (measurable_uStar α β (d := d)).comp
    (by exact ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd)) :
      Measurable fun v : (Fin d → ℝ) × Ω => ((t,v.1),N v.2))
  change Measurable (fun v : (Fin d → ℝ) × Ω => uStar α β (N v.2) (t,v.1)) at h
  refine ⟨h.aestronglyMeasurable,?_⟩
  change (∫⁻ v, ‖uStar α β (N v.2) (t,v.1)‖ₑ ∂(boxMeasure d R).prod P)<⊤
  rw [lintegral_prod _ h.eNorm.aemeasurable]
  simp_rw [Real.eNorm_eq_ofReal (uStar_nonneg _ _ _ _)]
  simp only [lintegral_uStar_eq hN hα hα2 hd hβ t _ ht,lintegral_const,one_mul]
  exact measure_lt_top _ _

theorem integrable_spatialMean (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) :
    Integrable (fun ω => spatialMean α β R t (N ω)) P :=
  (spatial_field_integrable hN hα hα2 hd hβ ht R).integral_prod_right.const_mul _

theorem ae_spatial_mass_monotone (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) :
    ∀ᵐ ω ∂P, Monotone (fun R => ∫ x, uStar α β (N ω) (t,x) ∂boxMeasure d R) := by
  have hAll : ∀ᵐ ω ∂P, ∀ n : ℕ, Integrable (fun x => uStar α β (N ω) (t,x)) (boxMeasure d n) :=
    ae_all_iff.mpr fun n => (spatial_field_integrable hN hα hα2 hd hβ ht n).prod_left_ae
  filter_upwards [hAll] with ω hω
  intro r s hrs
  have sub {a b : ℝ} (h : a≤b) : Icc (fun _ : Fin d => -a) (fun _=>a) ⊆ Icc (fun _=> -b) (fun _=>b) :=
    Icc_subset_Icc (fun _ => neg_le_neg h) (fun _ => h)
  obtain ⟨n,hn⟩ := exists_nat_ge s
  have hnInt : IntegrableOn (fun x => uStar α β (N ω) (t,x)) (Icc (fun _ : Fin d => -(n:ℝ)) (fun _=> (n:ℝ))) := hω n
  exact setIntegral_mono_set (hnInt.mono_set (sub hn)) (ae_of_all _ fun x => uStar_nonneg _ _ _ _) (ae_of_all _ fun x hx => sub hrs hx)

end StablePAM
