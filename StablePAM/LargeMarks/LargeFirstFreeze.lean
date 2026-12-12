import StablePAM.LargeMarks.MarkIndependence
import StablePAM.Moments.SmallMarkBounds

/-! The compensated moment inequality after freezing an independent mark band. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
namespace StablePAM

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ] {A B : Set (Atom X)} {p : ℝ}

/-- The random integrand may depend on the entire configuration in the independent
band A. The compensated integral uses the configuration in B on the original sample. -/
theorem lintegral_frozen_compInt_rpow_le (hN : SatisfiesMecke N P μ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hd : Disjoint A B) (F : Atom X → Measure (Atom X) → ℝ)
    (hF : Measurable (fun u : Atom X × Measure (Atom X) => F u.1 (finitize (μ.restrict A) u.2)))
    (hint : ∀ᵐ ω ∂P, (∫⁻ z, ‖F z ((N ω).restrict A)‖ₑ ∂μ.restrict B) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ‖(∫ z, F z ((N ω).restrict A) ∂(N ω).restrict B) -
      ∫ z, F z ((N ω).restrict A) ∂μ.restrict B‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) *
        ∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A)‖ₑ ^ p ∂μ.restrict B ∂P := by
  let J := fun m n : Measure (Atom X) => ‖(∫ z, F z m ∂n) - ∫ z, F z m ∂μ.restrict B‖ₑ ^ p
  let M := Measure (Atom X)
  let K : Kernel (M × M) (Atom X) := (finitize (μ.restrict B)).comap Prod.snd measurable_snd
  have hG : Measurable (fun v : (M × M) × Atom X => F v.2 (finitize (μ.restrict A) v.1.1)) :=
    hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hJ : Measurable (fun v : M × M => J (finitize (μ.restrict A) v.1) (finitize (μ.restrict B) v.2)) := by
    have hl := StronglyMeasurable.integral_kernel_prod_right (κ := K)
      (f := fun (v : M × M) z => F z (finitize (μ.restrict A) v.1)) hG.stronglyMeasurable
    have hr := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const (M × M) (μ.restrict B))
      (f := fun (v : M × M) z => F z (finitize (μ.restrict A) v.1)) hG.stronglyMeasurable
    exact (hl.measurable.sub hr.measurable).eNorm.pow_const p
  have ea := ae_finitize_eq (satisfiesMecke_restrict hN hA)
  simp only [Kernel.restrict_apply] at ea
  change (∫⁻ ω, J ((N ω).restrict A) ((N ω).restrict B) ∂P) ≤ _
  rw [lintegral_pair_restrict_finitize hN hA hB hd J hJ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ea,hint] with ω hfin hfirst
  let G := fun (z : Atom X) (_ : Measure (Atom X)) => F z ((N ω).restrict A)
  have mG : Measurable (uncurry G) := by
    have h := hF.comp (measurable_fst.prodMk (measurable_const (a := (N ω).restrict A)) :
      Measurable (fun v : Atom X × Measure (Atom X) => (v.1,(N ω).restrict A)))
    change Measurable (fun v : Atom X × Measure (Atom X) => F v.1 ((N ω).restrict A))
    simpa only [Function.comp_def,hfin] using h
  have hb := lintegral_compInt_rpow_le_of_sigmaFinite
    (meckeOn_of_satisfiesMecke (satisfiesMecke_restrict hN hB) univ) MeasurableSet.univ
    mG (by simp) (fun _ _ _ _ => rfl) (by simpa [G] using hfirst) hp hp2
  simpa only [G,J,compInt,Kernel.restrict_apply,lintegral_const,measure_univ,mul_one,poissonMomentCost] using hb

/-- The version with a single annealed L¹ hypothesis. -/
theorem lintegral_frozen_compInt_rpow_le_of_first_moment (hN : SatisfiesMecke N P μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (F : Atom X → Measure (Atom X) → ℝ)
    (hF : Measurable (fun u : Atom X × Measure (Atom X) => F u.1 (finitize (μ.restrict A) u.2)))
    (hint : (∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A)‖ₑ ∂μ.restrict B ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ‖(∫ z, F z ((N ω).restrict A) ∂(N ω).restrict B) -
      ∫ z, F z ((N ω).restrict A) ∂μ.restrict B‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) *
        ∫⁻ ω, ∫⁻ z, ‖F z ((N ω).restrict A)‖ₑ ^ p ∂μ.restrict B ∂P := by
  apply lintegral_frozen_compInt_rpow_le hN hA hB hd F hF _ hp hp2
  apply (ae_lt_top' _ hint).mono (fun _ h => h.ne)
  have H := hF.comp (measurable_snd.prodMk (((measurable_restrict_measure hA).comp N.measurable).comp measurable_fst) :
    Measurable (fun v : Ω × Atom X => (v.2,(N v.1).restrict A)))
  apply (H.eNorm.lintegral_prod_right' (ν := μ.restrict B)).aemeasurable.congr
  filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hA)] with ω he
  change finitize (μ.restrict A) ((N ω).restrict A) = (N ω).restrict A at he
  simp only [Function.comp_def,he]

/-- Both Bochner integrals of the frozen integrand are genuinely integrable on
the original sample. Sectionwise intensity integrability suffices. -/
theorem ae_integrable_frozen_compInt (hN : SatisfiesMecke N P μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (F : Atom X → Measure (Atom X) → ℝ)
    (hF : Measurable (fun u : Atom X × Measure (Atom X) => F u.1 (finitize (μ.restrict A) u.2)))
    (hint : ∀ᵐ ω ∂P, (∫⁻ z, ‖F z ((N ω).restrict A)‖ₑ ∂μ.restrict B) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun z => F z ((N ω).restrict A)) ((N ω).restrict B) ∧
      Integrable (fun z => F z ((N ω).restrict A)) (μ.restrict B) := by
  let M := Measure (Atom X)
  let K : Kernel (M × M) (Atom X) := (finitize (μ.restrict B)).comap Prod.snd measurable_snd
  let W := fun v : M × M => ∫⁻ z, ‖F z (finitize (μ.restrict A) v.1)‖ₑ ∂K v
  have mW : Measurable W :=
    ((hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) :
      Measurable (fun v : (M × M) × Atom X => F v.2 (finitize (μ.restrict A) v.1.1))).eNorm).lintegral_kernel_prod_right' (κ := K)
  have mT : MeasurableSet {v | W v < ∞} := measurableSet_lt mW measurable_const
  let a := fun ω => (N ω).restrict A
  let b := fun ω => (N ω).restrict B
  have ma : Measurable a := (measurable_restrict_measure hA).comp N.measurable
  have mb : Measurable b := (measurable_restrict_measure hB).comp N.measurable
  have ea := ae_finitize_eq (satisfiesMecke_restrict hN hA)
  have eb := ae_finitize_eq (satisfiesMecke_restrict hN hB)
  change ∀ᵐ ω ∂P, finitize (μ.restrict A) (a ω) = a ω at ea
  change ∀ᵐ ω ∂P, finitize (μ.restrict B) (b ω) = b ω at eb
  have hsection (v : Ω) (h : finitize (μ.restrict A) (a v) = a v) :
      Measurable (fun z => F z (a v)) := by
    have H := hF.comp (measurable_id.prodMk (measurable_const (a := a v)) :
      Measurable (fun z : Atom X => (z,a v)))
    simpa only [Function.comp_def,h,id_eq] using H
  have copy : ∀ᵐ v ∂P, ∀ᵐ u ∂P, W (a v,b u) < ∞ := by
    filter_upwards [ea,hint] with v hv hi
    let G := fun (z : Atom X) (_ : M) => F z (a v)
    have mG : Measurable (uncurry G) := (hsection v hv).comp (measurable_fst (β := M))
    have hu := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke (satisfiesMecke_restrict hN hB) univ)
      mG (by simp) (fun _ _ _ _ => rfl) (by simpa [G,a] using hi)
    filter_upwards [hu,eb] with u hInt hub
    change (∫⁻ z, ‖F z (finitize (μ.restrict A) (a v))‖ₑ ∂finitize (μ.restrict B) (b u)) < ∞
    rw [hv,hub]
    exact hInt.1.hasFiniteIntegral
  have mpair := (ma.comp (measurable_fst (β := Ω))).prodMk (mb.comp (measurable_snd (α := Ω)))
  have hjoint : ∀ᵐ ω ∂P, W (a ω,b ω) < ∞ := by
    apply (ae_map_iff (ma.prodMk mb).aemeasurable mT).mp
    have hmap : P.map (fun ω => (a ω,b ω)) = (P.prod P).map (fun v : Ω × Ω => (a v.1,b v.2)) :=
      map_pair_restrict_eq_independent hN hA hB hd
    rw [hmap]
    apply (ae_map_iff mpair.aemeasurable mT).mpr
    exact (Measure.ae_prod_iff_ae_ae (mpair mT)).mpr copy
  filter_upwards [hjoint,ea,eb,hint] with ω hw h1 h2 hi
  change (∫⁻ z, ‖F z (finitize (μ.restrict A) (a ω))‖ₑ ∂finitize (μ.restrict B) (b ω)) < ∞ at hw
  rw [h1,h2] at hw
  exact ⟨⟨(hsection ω h1).aestronglyMeasurable,hw⟩,⟨(hsection ω h1).aestronglyMeasurable,hi.lt_top⟩⟩

end StablePAM
