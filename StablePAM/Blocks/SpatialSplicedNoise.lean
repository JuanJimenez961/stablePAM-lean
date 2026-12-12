import StablePAM.Noise.DisjointNoise
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Independent full noises sharing the original configuration on prescribed disjoint domains. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
namespace StablePAM

variable {X Ω J : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The original probability space with a separate auxiliary copy at each site. -/
noncomputable abbrev spatialSpliceLaw (J : Type*) (P : Measure Ω) [IsProbabilityMeasure P] :
    Measure (Ω × (J → Ω)) := P.prod (Measure.infinitePi fun _ : J => P)

/-- Inside a site's set the configuration comes from the common original sample.
Outside it comes from the site's own independent auxiliary sample. -/
noncomputable def spatialSplicedNoise (N : Kernel Ω (Atom X)) (A : J → Set (Atom X))
    (hA : ∀ j, MeasurableSet (A j)) (j : J) : Kernel (Ω × (J → Ω)) (Atom X) :=
  (N.restrict (hA j)).comap Prod.fst measurable_fst +
    (N.restrict (hA j).compl).comap (fun w => w.2 j) ((measurable_pi_apply j).comp measurable_snd)

instance (N : Kernel Ω (Atom X)) [IsSFiniteKernel N] (A : J → Set (Atom X))
    (hA : ∀ j, MeasurableSet (A j)) (j : J) : IsSFiniteKernel (spatialSplicedNoise N A hA j) := by
  unfold spatialSplicedNoise
  infer_instance

theorem spatialSplicedNoise_apply (N : Kernel Ω (Atom X)) (A : J → Set (Atom X))
    (hA : ∀ j, MeasurableSet (A j)) (j : J) (w : Ω × (J → Ω)) :
    spatialSplicedNoise N A hA j w = (N w.1).restrict (A j) + (N (w.2 j)).restrict (A j)ᶜ := rfl

theorem spatialSplicedNoise_restrict (N : Kernel Ω (Atom X)) (A : J → Set (Atom X))
    (hA : ∀ j, MeasurableSet (A j)) (j : J) (w : Ω × (J → Ω)) :
    (spatialSplicedNoise N A hA j w).restrict (A j) = (N w.1).restrict (A j) := by
  simp [spatialSplicedNoise_apply, Measure.restrict_add, Measure.restrict_restrict (hA j)]

private theorem mecke_comap_section {B E S : Type*} [MeasurableSpace B] [MeasurableSpace E]
    [MeasurableSpace S] {M : Kernel B S} [IsSFiniteKernel M] {P : Measure B} {Q : Measure E}
    {μ : Measure S} (hM : SatisfiesMecke M P μ) {f : E → B} (hf : MeasurePreserving f Q P)
    {g : B → E} (hg : Measurable g) (hgf : RightInverse g f) :
    SatisfiesMecke (M.comap f hf.measurable) Q μ := by
  constructor
  intro F hF hF'
  simp only [Kernel.comap_apply] at hF hF' ⊢
  have hsection (b : B) : f (g b) = b := hgf b
  have hpair : Measurable (fun v : S × B => (v.1,g v.2)) := measurable_fst.prodMk (hg.comp measurable_snd)
  have mF : Measurable (fun v : S × B => F v.1 (M v.2)) := by
    simpa only [Function.comp_def,hsection] using hF.comp hpair
  have mF' : Measurable (fun v : S × B => F v.1 (M v.2+Measure.dirac v.1)) := by
    simpa only [Function.comp_def,hsection] using hF'.comp hpair
  have hleft : Measurable (fun b : B => ∫⁻ s, F s (M b) ∂M b) :=
    (mF.comp measurable_swap).lintegral_kernel_prod_right'
  rw [hf.lintegral_comp hleft,hM.mecke F mF mF']
  apply lintegral_congr
  intro s
  exact (hf.lintegral_comp (mF'.comp (measurable_const.prodMk measurable_id))).symm

variable {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ]

theorem satisfiesMecke_spatialSplicedNoise (hN : SatisfiesMecke N P μ) (A : J → Set (Atom X))
    (hA : ∀ j, MeasurableSet (A j)) (j : J) :
    SatisfiesMecke (spatialSplicedNoise N A hA j) (spatialSpliceLaw J P) μ := by
  let Q := Measure.infinitePi fun _ : J => P
  let f := fun w : Ω × (J → Ω) => (w.1,w.2 j)
  have hj : MeasurePreserving (fun θ : J → Ω => θ j) Q P :=
    ⟨measurable_pi_apply j,Measure.infinitePi_map_eval _ j⟩
  have hf : MeasurePreserving f (spatialSpliceLaw J P) (P.prod P) :=
    (MeasurePreserving.id P).prod hj
  have hM := satisfiesMecke_independent_add (satisfiesMecke_restrict hN (hA j))
      (satisfiesMecke_restrict hN (hA j).compl)
  rw [Measure.restrict_add_restrict_compl (hA j)] at hM
  exact mecke_comap_section hM hf (g := fun v : Ω × Ω => (v.1,fun _ : J => v.2))
    (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd)) (fun _ => rfl)

/-- The first coordinate preserves both the original sample law and its full Mecke equation. -/
theorem satisfiesMecke_spatialSpliceOriginal (J : Type*) (hN : SatisfiesMecke N P μ) :
    SatisfiesMecke (N.comap Prod.fst measurable_fst) (spatialSpliceLaw J P) μ :=
  mecke_comap_section hN measurePreserving_fst (g := fun ω => (ω,fun _ : J => ω))
    (measurable_id.prodMk (Measurable.of_eval fun _ => measurable_id)) (fun _ => rfl)

/-- Pair each of a mutually independent family with a fresh coordinate on a
product extension. The original variables may share an underlying sample. -/
theorem iIndepFun_with_site_copies {Y : Type*} [MeasurableSpace Y]
    {U : J → Ω → Y} (hU : iIndepFun U P) (mU : ∀ j, Measurable (U j)) :
    iIndepFun (fun j (w : Ω × (J → Ω)) => (U j w.1,w.2 j)) (spatialSpliceLaw J P) := by
  classical
  let Q := Measure.infinitePi fun _ : J => P
  let V := fun j (w : Ω × (J → Ω)) => (U j w.1,w.2 j)
  have mV (j : J) : Measurable (V j) :=
    ((mU j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  have coord (j : J) : MeasurePreserving (fun θ : J → Ω => θ j) Q P :=
    ⟨measurable_pi_apply j,Measure.infinitePi_map_eval _ j⟩
  have hind : iIndepFun (fun j (θ : J → Ω) => θ j) Q :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s T hm
  let g := fun j (y : Y) => if j ∈ s then P ((Prod.mk y) ⁻¹' T j) else 0
  have mg (j : J) : Measurable (g j) := by
    by_cases hj : j ∈ s
    · simpa only [g,ite_eq_left hj] using (measurable_measure_prodMk_left (ν := P) (hm j hj))
    · simp only [g,ite_eq_right hj,measurable_const]
  have hsingle (j : J) (hj : j ∈ s) (ω : Ω) :
      Q (Prod.mk ω ⁻¹' (V j ⁻¹' T j)) = g j (U j ω) := by
    change Q ((fun θ : J → Ω => θ j) ⁻¹' (Prod.mk (U j ω) ⁻¹' T j)) = _
    simp only [g,ite_eq_left hj]
    exact (coord j).measure_preimage (s := (Prod.mk (U j ω)) ⁻¹' T j)
      ((measurable_const.prodMk measurable_id) (hm j hj)).nullMeasurableSet
  have hcond (ω : Ω) :
      Q (Prod.mk ω ⁻¹' (⋂ j ∈ s, V j ⁻¹' T j)) = ∏ j ∈ s, g j (U j ω) := by
    simp only [preimage_iInter]
    have h := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind s
      (sets := fun j => Prod.mk (U j ω) ⁻¹' T j)
      (fun j hj => (measurable_const.prodMk measurable_id) (hm j hj))
    exact h.trans (Finset.prod_congr rfl fun j hj => hsingle j hj ω)
  change (P.prod Q) (⋂ j ∈ s, V j ⁻¹' T j) = ∏ j ∈ s, (P.prod Q) (V j ⁻¹' T j)
  rw [Measure.prod_apply (s.measurableSet_biInter fun j hj => mV j (hm j hj))]
  simp_rw [hcond]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s (fun j ω => g j (U j ω))
    (hU.comp g mg) (fun j => (mg j).comp (mU j))]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Measure.prod_apply (mV j (hm j hj))]
  exact lintegral_congr fun ω => (hsingle j hj ω).symm

/-- The full configurations are mutually independent for any index set.
Overlaps of the retained domains may have intensity zero. -/
theorem iIndepFun_spatialSplicedNoise (hN : SatisfiesMecke N P μ) (A : J → Set (Atom X))
    (hA : ∀ j, MeasurableSet (A j)) (hdisj : ∀ i j, i ≠ j → μ (A i ∩ A j) = 0) :
    iIndepFun (fun j w => spatialSplicedNoise N A hA j w) (spatialSpliceLaw J P) := by
  have hi := iIndepFun_with_site_copies (iIndepFun_restrict_noise hN A hA hdisj)
    (fun j => (measurable_restrict_measure (hA j)).comp N.measurable)
  exact hi.comp (fun j (z : Measure (Atom X) × Ω) => z.1 + (N z.2).restrict (A j)ᶜ)
    (fun j => measurable_fst.add ((measurable_restrict_measure (hA j).compl).comp (N.measurable.comp measurable_snd)))

end StablePAM
