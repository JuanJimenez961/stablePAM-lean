import StablePAM.Blocks.SelectedAtom
import StablePAM.Noise.RawMarkIntegral
import StablePAM.Blocks.LocalizationGrid
import StablePAM.Solution.Truncation

/-! Probability of the two large marks in one spatial unit cell. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace StablePAM
variable {d : ℕ}

noncomputable def firstPairTimes (t : ℝ) := Ico (t/4) (t/3)
noncomputable def secondPairTimes (t : ℝ) := Ico (2*t/3) (3*t/4)
noncomputable def pairAtomWindow (Θ : Set ℝ) (c : Fin d → ℤ) : Set (Atom (Fin d → ℝ)) :=
  Θ ×ˢ (spatialGridCell 1 c ×ˢ Ioi 1)

lemma measurableSet_pairAtomWindow {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (c : Fin d → ℤ) :
    MeasurableSet (pairAtomWindow Θ c) := hΘ.prod ((measurableSet_spatialGridCell ..).prod measurableSet_Ioi)

noncomputable def rawPairConfig (E F : Set (Atom (Fin d → ℝ))) (β A σ : ℝ) :
    Set (Measure (Atom (Fin d → ℝ))) := {m | m E=1 ∧ m F=1 ∧
      (β*(selectedAtom (m.restrict E)).2.2,β*(selectedAtom (m.restrict F)).2.2) ∈ pairMarkSet A σ}

lemma measurableSet_rawPairConfig {E F : Set (Atom (Fin d → ℝ))} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (β A σ : ℝ) : MeasurableSet (rawPairConfig E F β A σ) := by
  let Z := fun (D : Set (Atom (Fin d → ℝ))) (m : Measure (Atom (Fin d → ℝ))) => β*(selectedAtom (m.restrict D)).2.2
  have hZ (D) (hD : MeasurableSet D) : Measurable (Z D) := measurable_const.mul
    (measurable_selectedAtom.comp (measurable_restrict_measure hD)).snd.snd
  have h1 : MeasurableSet {m : Measure (Atom (Fin d → ℝ)) | m E=1} := Measure.measurable_coe hE (measurableSet_singleton 1)
  have h2 : MeasurableSet {m : Measure (Atom (Fin d → ℝ)) | m F=1} := Measure.measurable_coe hF (measurableSet_singleton 1)
  exact h1.inter (h2.inter (((hZ E hE).prodMk (hZ F hF)) (measurableSet_pairMarkSet A σ)))

lemma intensity_pairAtomWindow {Θ : Set ℝ} (c : Fin d → ℤ) {α : ℝ} (ha : 0<α) :
    intensity d α (pairAtomWindow Θ c)=volume Θ := by
  simp [intensity,pairAtomWindow,volume_spatialGridCell zero_lt_one,levyMeasure_Ioi ha zero_lt_one]

private lemma scaled_mark_law {Θ : Set ℝ} (c : Fin d → ℤ) {α β : ℝ} (ha : 0<α) (hb : 0<β) :
    ((intensity d α).restrict (pairAtomWindow Θ c)).map (fun p => β*p.2.2) =
    (volume Θ * ENNReal.ofReal (β^α)) • ((levyMeasure α).restrict (Ioi β)) := by
  let L := fun x : ℝ => β*x
  have hm : Measurable L := measurable_const.mul measurable_id
  have hpre : L ⁻¹' Ioi β = Ioi 1 := by
    ext x; change β<β*x ↔ 1<x; calc
      β<β*x ↔ β*1<β*x := by rw [mul_one]
      _ ↔ _ := mul_lt_mul_iff_right₀ hb
  change ((intensity d α).restrict (pairAtomWindow Θ c)).map (L ∘ Prod.snd ∘ Prod.snd) = _
  rw [intensity,pairAtomWindow,← Measure.prod_restrict,← Measure.prod_restrict,
    ← Measure.map_map hm (measurable_snd.comp measurable_snd),← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,volume_spatialGridCell zero_lt_one]
  simp only [one_pow,ENNReal.ofReal_one,one_smul]
  rw [Measure.map_smul _ hm.aemeasurable,← hpre,← Measure.restrict_map hm measurableSet_Ioi,map_mul_levyMeasure ha.le hb,
    Measure.restrict_smul,smul_smul]

/-- The raw pair event has exactly the probability given by the two-mark integral.
The prefactor accounts for one and only one mark in each window. -/
theorem probability_rawPair {Ω : Type*} [MeasurableSpace Ω] {N : Kernel Ω (Atom (Fin d → ℝ))}
    [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P] {α β A σ t : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 0<α) (hb : 0<β) (hA : 1<A)
    (hmin : β ≤ A^(1/4:ℝ)) (ht : 0<t) (c : Fin d → ℤ) :
    P (N ⁻¹' rawPairConfig (pairAtomWindow (firstPairTimes t) c) (pairAtomWindow (secondPairTimes t) c) β A σ) =
    ENNReal.ofReal (exp (-t/6)*(t/12)^2*α^2*β^(2*α)*pairMarkIntegral α A σ) := by
  let E := pairAtomWindow (firstPairTimes t) c
  let F := pairAtomWindow (secondPairTimes t) c
  have hE : MeasurableSet E := measurableSet_pairAtomWindow measurableSet_Ico _
  have hF : MeasurableSet F := measurableSet_pairAtomWindow measurableSet_Ico _
  have mE : intensity d α E=ENNReal.ofReal (t/12) := by
    rw [intensity_pairAtomWindow c ha,firstPairTimes,Real.volume_Ico]; congr 1; ring
  have mF : intensity d α F=ENNReal.ofReal (t/12) := by
    rw [intensity_pairAtomWindow c ha,secondPairTimes,Real.volume_Ico]; congr 1; ring
  have hd : intensity d α (E ∩ F)=0 := by
    rw [show E∩F=∅ from eq_empty_iff_forall_notMem.mpr fun p hp => by
      have h₁ : p.1<t/3 := hp.1.1.2
      have h₂ : 2*t/3 ≤ p.1 := hp.2.1.1
      linarith,measure_empty]
  let Z := fun p : Atom (Fin d → ℝ) => β*p.2.2
  have hZ : Measurable Z := measurable_const.mul (measurable_snd.comp measurable_snd)
  let D := pairMarkSet A σ
  have hD := measurableSet_pairMarkSet A σ
  have loc := probability_selected_pair hN hE hF (mE.trans_ne ENNReal.ofReal_ne_top)
    (mF.trans_ne ENNReal.ofReal_ne_top) hd ((hZ.prodMap hZ) hD)
  change P (N ⁻¹' rawPairConfig E F β A σ) = _
  change _ = _ at loc
  refine loc.trans ?_
  rw [← Measure.map_apply (hZ.prodMap hZ) hD,← Measure.map_prod_map _ _ hZ hZ,
    scaled_mark_law c ha hb,scaled_mark_law c ha hb,← intensity_pairAtomWindow c ha,
    ← intensity_pairAtomWindow c ha,mE,mF,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    Measure.prod_restrict,smul_apply,Measure.restrict_apply hD]
  have hsub : D ⊆ Ioi β ×ˢ Ioi β := fun w hw => ⟨hmin.trans_lt hw.1.1.1,hmin.trans_lt hw.1.2.1⟩
  rw [inter_eq_left.mpr hsub,levy_pairMarkSet ha hA,ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have he : exp (-(t/12))*exp (-(t/12))=exp (-t/6) := by rw [←exp_add]; congr 1; ring
  have hp : β^α * β^α = β^(2*α) := by rw [← Real.rpow_add hb]; congr 1; ring
  calc
    _ = ENNReal.ofReal (exp (-(t/12))*exp (-(t/12))*(t/12*(t/12))*(β^α*β^α)*(α^2*pairMarkIntegral α A σ)) := by
      simp only [ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (by positivity : 0≤t/12),
        ENNReal.ofReal_mul (Real.rpow_nonneg hb.le α),ENNReal.ofReal_mul (by positivity : 0≤exp (-(t/12))*exp (-(t/12))),
        ENNReal.ofReal_mul (by positivity : 0≤exp (-(t/12))*exp (-(t/12))*(t/12*(t/12))),
        ENNReal.ofReal_mul (by positivity : 0≤exp (-(t/12))*exp (-(t/12))*(t/12*(t/12))*(β^α*β^α))]
      ac_rfl
    _ = _ := by rw [he,hp]; congr 1; ring

end StablePAM
