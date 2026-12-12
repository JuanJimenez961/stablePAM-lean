import StablePAM.Blocks.RawPairEvent
import StablePAM.LargeMarks.IndependentFreezing
import StablePAM.Blocks.PairCoefficient
import StablePAM.Blocks.SpatialBlockHeat

/-! Freezing the actual large atoms against the small-mark coefficient. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace StablePAM
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {N : Kernel Ω (At d)} [IsSFiniteKernel N]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β p t : ℝ}

/-- A qualified event for two prescribed large-atom windows. The lower bound
freezes their actual selected locations against the independent small noise. -/
theorem exists_frozen_pair_cell (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0<β) (ht : 0<t) (hp : α<p)
    (B : Measure (Fin d → ℝ)) [IsFiniteMeasure B] {E F : Set (At d)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEf : intensity d α E≠⊤) (hFf : intensity d α F≠⊤)
    (hEL : E⊆markSet (Ioi 1)) (hFL : F⊆markSet (Ioi 1))
    (htime : ∀ e ∈ E, ∀ v ∈ F, 0<e.1 ∧ e.1<v.1 ∧ v.1<t)
    {A σ h θ : ℝ} (hh : 0<h) (hθ : 0≤θ)
    (hprob : ∀ e ∈ E, ∀ v ∈ F, θ ≤ P.real {ω | h ≤
       pairLimitCoefficient α β t (pairDyadicCutoff α p) B (N ω) e v}) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ N ⁻¹' rawPairConfig E F β A σ ∧
      θ * P.real (N ⁻¹' rawPairConfig E F β A σ) ≤ P.real G ∧
      ∀ᵐ ω ∂P, ω∈G → σ*A*h < ∫ x, uStar α β (N ω) (t,x) ∂B := by
  classical
  let L : Set (At d) := markSet (Ioi 1)
  let S : Set (At d) := markSet (Ioc 0 1)
  let X := fun ω => (N ω).restrict L
  let Y := fun ω => (N ω).restrict S
  have hmL : MeasurableSet L := measurableSet_markSet measurableSet_Ioi
  have hmS : MeasurableSet S := measurableSet_markSet measurableSet_Ioc
  have hX : Measurable X := (measurable_restrict_measure hmL).comp N.measurable
  have hY : Measurable Y := (measurable_restrict_measure hmS).comp N.measurable
  have hind : IndepFun X Y P := indepFun_restrict_config hN hmL hmS
    (disjoint_left.mpr fun e he hs => he.not_ge hs.2)
  let T := fun m : Measure (At d) => (selectedAtom (m.restrict E),selectedAtom (m.restrict F))
  have mT : Measurable T := (measurable_selectedAtom.comp (measurable_restrict_measure hE)).prodMk
    (measurable_selectedAtom.comp (measurable_restrict_measure hF))
  let U := rawPairConfig E F β A σ ∩ T ⁻¹' (E ×ˢ F)
  have mU : MeasurableSet U := (measurableSet_rawPairConfig hE hF ..).inter (mT (hE.prod hF))
  have eqT (ω) : T (X ω)=T (N ω) := by simp only [T,X,L,Measure.restrict_restrict_of_subset hEL,Measure.restrict_restrict_of_subset hFL]
  have eqraw (ω) : X ω∈rawPairConfig E F β A σ ↔ N ω∈rawPairConfig E F β A σ := by
    simp only [X,L,rawPairConfig,mem_ofPred_eq,Measure.restrict_apply hE,Measure.restrict_apply hF,
      inter_eq_left.mpr hEL,inter_eq_left.mpr hFL,Measure.restrict_restrict_of_subset hEL,Measure.restrict_restrict_of_subset hFL]
  have massU : P (X ⁻¹' U)=P (N ⁻¹' rawPairConfig E F β A σ) := by
    apply measure_congr
    filter_upwards [ae_selectedAtom_of_count_one hN hE hEf,ae_selectedAtom_of_count_one hN hF hFf] with ω he hv
    change (X ω∈rawPairConfig E F β A σ ∧ T (X ω)∈E×ˢ F) ↔ N ω∈rawPairConfig E F β A σ
    rw [eqraw,eqT]
    exact ⟨And.left,fun w => ⟨w,(he w.1).1,(hv w.2.1).1⟩⟩
  obtain ⟨C,mC,eC⟩ := exists_small_pairCoefficient hN β t (pairDyadicCutoff α p)
    (fun j => pow_nonneg (Real.rpow_nonneg (by norm_num) _) j) B
  let Z : Set (Measure (At d) × Measure (At d)) := {v | h ≤ C (T v.1,v.2)}
  have mZ : MeasurableSet Z := measurableSet_le measurable_const
    (mC.comp ((mT.comp measurable_fst).prodMk measurable_snd))
  let G := (X ⁻¹' U) ∩ (fun ω => (X ω,Y ω)) ⁻¹' Z
  have mG : MeasurableSet G := (hX mU).inter ((hX.prodMk hY) mZ)
  have low := probability_freeze_independent_lower hX hY hind mU mZ (p := ENNReal.ofReal θ) (by
    intro m hm
    have msec : MeasurableSet (Prod.mk m ⁻¹' Z) := measurable_prodMk_left mZ
    rw [Measure.map_apply hY msec]
    have eqp : P (Y ⁻¹' (Prod.mk m ⁻¹' Z)) =
      P {ω | h ≤ pairLimitCoefficient α β t (pairDyadicCutoff α p) B (N ω) (T m).1 (T m).2} := by
      apply measure_congr
      filter_upwards [eC] with ω hw
      change (h ≤ C (T m,Y ω)) ↔ _
      rw [show C (T m,Y ω)=_ from hw (T m).1 (T m).2]
    rw [eqp]
    exact (ENNReal.ofReal_le_ofReal (hprob _ hm.2.1 _ hm.2.2)).trans (ENNReal.ofReal_toReal_le))
  rw [massU] at low
  refine ⟨G,mG,(fun ω hω => (eqraw ω).mp hω.1.1),?_,?_⟩
  · have H := ENNReal.toReal_mono (measure_ne_top P G) low
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hθ,Measure.real] using H
  · filter_upwards [eC,ae_selectedAtom_of_count_one hN hE hEf,ae_selectedAtom_of_count_one hN hF hFf,
      ae_fullSpatialMass_two_atoms_dyadic hN ha ha2 hd hβ.le ht.le hp B] with ω hC he hv hmass
    intro hω
    have raw := (eqraw ω).mp hω.1.1
    have he' := he raw.1
    have hv' := hv raw.2.1
    let q := T (N ω)
    have ht' := htime q.1 he'.1 q.2 hv'.1
    have H := hmass q.1 q.2 he'.2 hv'.2 (hEL he'.1) (hFL hv'.1) ht'.1 ht'.2.1 ht'.2.2
    have hcoef := hω.2
    change h ≤ C (T (X ω),Y ω) at hcoef
    rw [eqT] at hcoef
    change h ≤ C ((q.1,q.2),(N ω).restrict (markSet (Ioc 0 1))) at hcoef
    rw [hC] at hcoef
    have htgt : σ*A<(β*q.1.2.2)*(β*q.2.2.2) := raw.2.2.2
    have hprod : 0 ≤ β^2*q.1.2.2*q.2.2.2 := mul_nonneg (mul_nonneg (sq_nonneg β)
      ((zero_lt_one.trans (hEL he'.1)).le)) (zero_lt_one.trans (hFL hv'.1)).le
    calc σ*A*h < ((β*q.1.2.2)*(β*q.2.2.2))*h := mul_lt_mul_of_pos_right htgt hh
         _ = β^2*q.1.2.2*q.2.2.2*h := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hcoef hprod).trans H

end StablePAM
