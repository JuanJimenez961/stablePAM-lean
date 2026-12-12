import StablePAM.Blocks.FrozenCell
import StablePAM.Blocks.PairDyadicProbability

/-! Uniform local certificate for the actual PAM in Proposition 5.1. -/
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal Topology
namespace StablePAM

noncomputable def pairCellThreshold (d : ℕ) (α B t : ℝ) : ℝ :=
  exp (-(α*B*t/(α-1))) * ((Real.sqrt (Real.pi*t))⁻¹^d * exp (-(3*(d:ℝ))/(2*t))) * (3/4) / 8

noncomputable def pairCellSuccess (d : ℕ) (α p B t : ℝ) : ℝ :=
  (2*pairProbabilityK d α p B t)^(-3*p/(p-1))

theorem pairCellThreshold_pos (d : ℕ) (α B : ℝ) {t : ℝ} (ht : 0<t) :
    0<pairCellThreshold d α B t := by unfold pairCellThreshold; positivity

theorem pairCellSuccess_pos (d : ℕ) (α p B t : ℝ) : 0<pairCellSuccess d α p B t := by
  unfold pairCellSuccess pairProbabilityK; positivity

theorem exists_qualified_pair_cell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β β₀ t p b L A σ : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0<β) (hb : β≤β₀) (ht : 0<t) (hp : α<p) (hp2 : p<2) (hdp : (d:ℝ)*(p-1)/2<1)
    (hwidth : 0<b) (hL : 0≤L) (hret : (3:ℝ)/4 ≤ 1-2*(d:ℝ)*exp (-(L^2)/(2*t)))
    {k c : Fin d → ℤ} (hc : c∈spatialUnitCells b L k) :
    ∃ G : Set Ω, MeasurableSet G ∧
      G ⊆ N ⁻¹' rawPairConfig (pairAtomWindow (firstPairTimes t) c) (pairAtomWindow (secondPairTimes t) c) β A σ ∧
      pairCellSuccess d α p β₀ t * P.real (N ⁻¹' rawPairConfig (pairAtomWindow (firstPairTimes t) c)
        (pairAtomWindow (secondPairTimes t) c) β A σ) ≤ P.real G ∧
      ∀ᵐ ω ∂P, ω∈G → σ*A*pairCellThreshold d α β₀ t < ∫ x in spatialBlockCore b L k, uStar α β (N ω) (t,x) := by
  let E := pairAtomWindow (firstPairTimes t) c
  let F := pairAtomWindow (secondPairTimes t) c
  let B := spatialBlockCore b L k
  have hi : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr <|
    ne_top_of_le_ne_top (by simp [volume_spatialGridCell hwidth]) (measure_mono (spatialBlockCore_subset_cell b hL k))
  have hE : MeasurableSet E := measurableSet_pairAtomWindow measurableSet_Ico c
  have hF : MeasurableSet F := measurableSet_pairAtomWindow measurableSet_Ico c
  have hefin : intensity d α E≠⊤ := by rw [intensity_pairAtomWindow c (zero_lt_one.trans ha)]; simp [firstPairTimes]
  have hffin : intensity d α F≠⊤ := by rw [intensity_pairAtomWindow c (zero_lt_one.trans ha)]; simp [secondPairTimes]
  have bounds (e) (he : e∈E) (v) (hv : v∈F) : 0<e.1 ∧ e.1<v.1 ∧ v.1<t ∧ t/3≤v.1-e.1 ∧ v.1-e.1≤t/2 := by
    have ht₁ : t/4 ≤ e.1 ∧ e.1<t/3 := he.1
    have ht₂ : 2*t/3 ≤ v.1 ∧ v.1<3*t/4 := hv.1
    grind
  have dh : (d:ℝ)*(α-1)/2<1 := by
    have h := mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) (sub_nonneg.mpr hp.le)
    linarith
  apply exists_frozen_pair_cell hN ha (hp.trans hp2) dh hβ ht hp (volume.restrict B) hE hF hefin hffin
    (fun _ he => he.2.2) (fun _ hv => hv.2.2) (fun e he v hv => ⟨(bounds e he v hv).1,(bounds e he v hv).2.1,(bounds e he v hv).2.2.1⟩)
    (pairCellThreshold_pos d α β₀ ht) (pairCellSuccess_pos d α p β₀ t).le
  intro e he v hv
  obtain ⟨he0,hev,hvt,hgap,hgap'⟩ := bounds e he v hv
  have H := pairLimitCoefficient_probability hN ha hβ.le hb hp hp2 hdp B e v he0.le hev.le hvt
  apply H.trans (measureReal_mono _ (measure_ne_top _ _))
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  apply le_trans _ hω
  have hpos := unit_cell_heat_lower ht hgap hgap' hv.2.1 he.2.1
  have hm := spatialUnitCell_retained_heat_mass (sub_pos.mpr hvt)
    (show t-v.1 ≤ t by linarith) hL hc hv.2.1
  have hm' : (3:ℝ)/4 ≤ (∫⁻ x in B, heat (t-v.1) x v.2.1).toReal := by
    simpa only [B,heat_comm (t-v.1) v.2.1] using hret.trans hm
  unfold pairCellThreshold
  exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpos (exp_pos _).le)
    hm' (by norm_num) (mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg)) (by norm_num)

end StablePAM
