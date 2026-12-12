import StablePAM.Comparison.ComparisonLawTransfer
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Comparison of a sum of dependent block masses with the sum of independent copies
of those exact masses, via independent local projections. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal Function
namespace StablePAM
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Sum law for independent variables with the prescribed individual block laws. -/
noncomputable def independentBlockSumLaw (P : Measure Ω) (X : ι → Ω → ℝ) : Measure ℝ :=
  (Measure.pi (fun i => P.map (X i))).map (fun v : ι → ℝ => ∑ i, v i)

theorem charFun_independentBlockSumLaw (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i)) :
    charFun (independentBlockSumLaw P X) = ∏ i, charFun (P.map (X i)) := by
  exact charFun_map_sum_pi_eq_prod _

theorem isProbabilityMeasure_independentBlockSumLaw (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i)) :
    IsProbabilityMeasure (independentBlockSumLaw P X) := by
  unfold independentBlockSumLaw
  infer_instance

private theorem measurable_rowSum (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i)) :
    Measurable (fun ω => ∑ i, X i ω) := Finset.measurable_fun_sum _ (fun i _ => hm i)

private theorem integral_row_abs_sub (X Y : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) P) (hY : ∀ i, Integrable (Y i) P) :
    (∫ ω, |(∑ i, X i ω)-∑ i,Y i ω| ∂P) ≤ ∑ i, ∫ ω, |X i ω-Y i ω| ∂P := by
  have ha : ∀ i, Integrable (fun ω => |X i ω-Y i ω|) P := fun i => ((hX i).sub (hY i)).abs
  rw [← integral_finsetSum _ (fun i _ => ha i)]
  apply integral_mono ((integrable_finsetSum _ (fun i _ => hX i)).sub (integrable_finsetSum _ (fun i _ => hY i))).abs
    (integrable_finsetSum _ (fun i _ => ha i))
  intro ω
  change |(∑ i, X i ω)-∑ i,Y i ω| ≤ ∑ i, |X i ω-Y i ω|
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Coupling distance to the product of the true block laws. The auxiliary variables Y
need only be independent and close to X. -/
theorem wassersteinOne_independentBlockSum (X Y : ι → Ω → ℝ) (Z : Ω → ℝ) (hI : iIndepFun Y P)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i)) (hZm : Measurable Z)
    (hX : ∀ i, Integrable (X i) P) (hY : ∀ i, Integrable (Y i) P) (hZ : Integrable Z P) :
    wassersteinOne (P.map Z) (independentBlockSumLaw P X) ≤ ENNReal.ofReal (
      (∫ ω, |Z ω-∑ i,X i ω| ∂P)+2*∑ i, ∫ ω, |X i ω-Y i ω| ∂P) := by
  classical
  let Q := Measure.pi (fun _ : ι => P)
  let cp (V : ι → Ω → ℝ) (i : ι) (ω : ι → Ω) := V i (ω i)
  let S (V : ι → Ω → ℝ) (ω : Ω) := ∑ i,V i ω
  let S' (V : ι → Ω → ℝ) (ω : ι → Ω) := ∑ i,V i (ω i)
  have hmS (V : ι → Ω → ℝ) (hm : ∀ i, Measurable (V i)) : Measurable (S V) := measurable_rowSum V hm
  have hmS' (V : ι → Ω → ℝ) (hm : ∀ i, Measurable (V i)) : Measurable (S' V) := measurable_rowSum (cp V) (fun i => (hm i).comp (measurable_pi_apply i))
  have hcp (V : ι → Ω → ℝ) (hi : ∀ i, Integrable (V i) P) (i : ι) : Integrable (cp V i) Q :=
    (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable (hi i)
  have hiS (V : ι → Ω → ℝ) (hi : ∀ i, Integrable (V i) P) : Integrable (S V) P := integrable_finsetSum _ (fun i _ => hi i)
  have hiS' (V : ι → Ω → ℝ) (hi : ∀ i, Integrable (V i) P) : Integrable (S' V) Q := integrable_finsetSum _ (fun i _ => hcp V hi i)
  have hv (V : ι → Ω → ℝ) (hm : ∀ i, Measurable (V i)) : Q.map (S' V) = independentBlockSumLaw P V := by
    have H := measurePreserving_pi (fun _ : ι => P) (fun i => P.map (V i))
      (fun i => (show MeasurePreserving (V i) P (P.map (V i)) from ⟨hm i,rfl⟩))
    have hsum := measurable_rowSum (fun i (z : ι → ℝ) => z i) (fun i => measurable_pi_apply i)
    unfold independentBlockSumLaw
    rw [← H.map_eq,Measure.map_map hsum H.measurable]; rfl
  have hy : P.map (S Y) = Q.map (S' Y) := by
    rw [hv Y hYm,independentBlockSumLaw,← hI.map_fun_eq_pi_map (fun i => (hYm i).aemeasurable),
      Measure.map_map (measurable_rowSum _ (fun i => measurable_pi_apply i)) (Measurable.of_eval hYm)]
    rfl
  have hcpE (i : ι) : (∫ ω, |cp X i ω-cp Y i ω| ∂Q) = ∫ ω, |X i ω-Y i ω| ∂P := by
    let ev := measurePreserving_eval (fun _ : ι => P) i
    exact (integral_map ev.measurable.aemeasurable (continuous_abs.measurable.comp ((hXm i).sub (hYm i))).aestronglyMeasurable).symm.trans
      (by rw [ev.map_eq]; rfl)
  rw [← hv X hXm]
  apply wassersteinOne_le_of_lipschitz
    ((integrable_map_measure aestronglyMeasurable_id hZm.aemeasurable).mpr hZ)
    ((integrable_map_measure aestronglyMeasurable_id (hmS' X hXm).aemeasurable).mpr (hiS' X hX))
  intro f hf
  have eq : (∫ ω, f (S Y ω) ∂P) = ∫ ω, f (S' Y ω) ∂Q := by
    rw [← integral_map (hmS Y hYm).aemeasurable hf.continuous.aestronglyMeasurable,hy,
      integral_map (hmS' Y hYm).aemeasurable hf.continuous.aestronglyMeasurable]
  have h1 := SectionFour.lipschitz_integral_sub_le hf hZ (hiS X hX)
  have h2 := (SectionFour.lipschitz_integral_sub_le hf (hiS X hX) (hiS Y hY)).trans (integral_row_abs_sub X Y hX hY)
  have h3 := (SectionFour.lipschitz_integral_sub_le hf (hiS' X hX) (hiS' Y hY)).trans (integral_row_abs_sub (cp X) (cp Y) (hcp X hX) (hcp Y hY))
  simp_rw [hcpE] at h3
  rw [integral_map hZm.aemeasurable hf.continuous.aestronglyMeasurable,integral_map (hmS' X hXm).aemeasurable hf.continuous.aestronglyMeasurable]
  apply abs_le.mpr
  constructor <;> linarith only [eq,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2]

end StablePAM
