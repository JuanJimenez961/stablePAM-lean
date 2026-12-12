import StablePAM.Blocks.IndependentBlockComparison
import StablePAM.Blocks.SpatialBlockGeometry
import StablePAM.Blocks.FullThinSet
import StablePAM.Corollaries.SpatialMean

/-! Independent-block approximation for the normalized full spatial average. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal
namespace StablePAM
open WindowFubini SectionFour
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t R b L q : ℝ}

/-- Normalized mass of one block of the full solution, clipped to the observation window. -/
noncomputable def spatialBlockMass (N : Kernel Ω (Atom (Fin d → ℝ))) (α β t R b L : ℝ)
    (i : Fin d → ℤ) (ω : Ω) : ℝ :=
  ∫ x in spatialBlockWindow d R ∩ spatialBlockCore b L i,
    (R^(-(d:ℝ)/α)/β)*(uStar α β (N ω) (t,x)-1)

noncomputable def spatialIndependentSumLaw (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β t R b L : ℝ) : Measure ℝ :=
  independentBlockSumLaw P (fun i : ↥(spatialBlockIndices d R b) => spatialBlockMass N α β t R b L i)

attribute [local irreducible] spatialBlockIndices

lemma measurable_spatialBlockMass (i : Fin d → ℤ) : Measurable (spatialBlockMass N α β t R b L i) := by
  have h := (measurable_uStar α β (d := d)).comp
    (by exact ((measurable_const.prodMk measurable_snd).prodMk (N.measurable.comp measurable_fst)) :
      Measurable fun v : Ω × (Fin d → ℝ) => ((t,v.2),N v.1))
  exact (measurable_const.mul (h.sub measurable_const)).stronglyMeasurable.integral_prod_right'.measurable

instance : IsProbabilityMeasure (spatialIndependentSumLaw N P α β t R b L) := by
  unfold spatialIndependentSumLaw independentBlockSumLaw
  infer_instance

/-- The characteristic function of the independent sum factors into the true block laws. -/
theorem charFun_spatialIndependentSumLaw :
    charFun (spatialIndependentSumLaw N P α β t R b L) =
      ∏ i : ↥(spatialBlockIndices d R b), charFun (P.map (spatialBlockMass N α β t R b L i)) :=
  charFun_map_sum_pi_eq_prod _

set_option maxHeartbeats 1000000 in
/-- A finite-radius version of the independent-block reduction in Section 5. The
only two error terms are the exponential localization and the thin-set moment estimate. -/
theorem wassersteinOne_spatialIndependentSumLaw_of_moment_sharp {M : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hβ : 0<β) (hM : 0≤M) (hq : 1<q) (hqa : q<α)
    (hInt : ∀ x, Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P)
    (hMom : ∀ x, (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ M) (hL : 0<L) (hLb : 4*L≤b) (hbR : b≤R) :
    wassersteinOne (fullWindowLaw N P α β R t) (spatialIndependentSumLaw N P α β t R b L) ≤
      ENNReal.ofReal ((R^(-(d:ℝ)/α)/β) *
        (8*(d:ℝ)*Real.exp (-(L^2)/(2*t))*(2*R)^d +
         2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*L^((d:ℝ)*(1-1/q))*
           (2*(d:ℝ)*4^d*R^d*L/b)^(1/q))) := by
  classical
  let J := ↥(spatialBlockIndices d R b)
  let W := spatialBlockWindow d R
  let D := spatialBlockCorridor d R b L
  let E (i : J) := W ∩ spatialBlockCore b L i.val
  let U (i : J) := spatialGridCell b i.val
  let k := R^(-(d:ℝ)/α)/β
  let C := 4*(d:ℝ)*Real.exp (-(L^2)/(2*t))
  let T := (2:ℝ)^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*L^((d:ℝ)*(1-1/q))
  let F (ω : Ω) (x : Fin d → ℝ) := k*(uStar α β (N ω) (t,x)-1)
  let X (i : J) := spatialBlockMass N α β t R b L i.val
  let A (i : J) := spatialAtomSet (U i)
  let m (i : J) := MeasurableSpace.comap (fun ω => (N ω).restrict (A i)) inferInstance
  let Y (i : J) := P[X i|m i]
  let Z (ω : Ω) := fullWindowAverage α β R t (N ω)
  have hb : 0<b := by linarith
  have hR := hb.trans_le hbR
  have hk : 0≤k := by dsimp [k]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hq0 : 0<q := by linarith
  have hW : MeasurableSet W := measurableSet_Icc
  have hWb : Bornology.IsBounded W := isCompact_Icc.isBounded
  have hE (i : J) : MeasurableSet (E i) := hW.inter (measurableSet_spatialBlockCore b L i.val)
  have hsub (i : J) : E i ⊆ W := inter_subset_left
  have hUs (i : J) : MeasurableSet (U i) := measurableSet_spatialGridCell b i.val
  have hdU : Pairwise (Disjoint on U) := fun i j hij => @pairwiseDisjoint_spatialGridCell d b hb i.val j.val (fun hh => hij (Subtype.ext hh))
  have hEU (i : J) : E i ⊆ U i := inter_subset_right.trans (spatialBlockCore_subset_cell b hL.le i.val)
  have hdE : Pairwise (Disjoint on E) := fun i j hij => (@hdU i j hij).mono (hEU i) (hEU j)
  have hEW : (⋃ i, E i) ⊆ W := iUnion_subset hsub
  have hD : D = W \ ⋃ i, E i := by ext x; simp [D,W,E,spatialBlockCorridor,J]; tauto
  have hA (i : J) : MeasurableSet (A i) := measurableSet_spatialAtomSet (hUs i)
  have hInd : iIndepFun Y P := by
    apply iIndepFun_condExp_restrict_noise hN A hA _ X
    intro i j hij
    rw [show A i ∩ A j = ∅ from disjoint_iff_inter_eq_empty.mp ((hdU hij).preimage _),measure_empty]
  have hYm (i : J) : Measurable (Y i) := stronglyMeasurable_condExp.measurable.mono
    (((measurable_restrict_measure (hA i)).comp N.measurable).comap_le) le_rfl
  have hUprod := spatial_field_integrable hN ha ha2 hd hβ.le ht.le R
  have hprod : Integrable (fun v : (Fin d → ℝ) × Ω => F v.2 v.1) ((boxMeasure d R).prod P) :=
    (hUprod.sub (integrable_const _)).const_mul _
  have hXi (i : J) : Integrable (X i) P :=
    (hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (hsub i)) le_rfl)).integral_prod_right
  have hZi : Integrable Z P := integrable_fullWindowAverage hN ha ha2 hd hβ.le ht.le
  have hgen := wassersteinOne_independentBlockSum X Y Z hInd (fun i => measurable_spatialBlockMass (N := N) (α := α) (β := β) (t := t) (R := R) (b := b) (L := L) i) hYm
    measurable_fullWindowAverage hXi (fun _ => integrable_condExp) hZi
  apply hgen.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmass : volume.real W = (2*R)^d := by
    change (volume (Icc _ _)).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith)]
    simp [show R- -R=2*R by ring]
  have hsum : ∑ i, volume.real (E i) ≤ volume.real W := by
    rw [← measureReal_iUnion_fintype hdE hE (fun i => (hWb.subset (hsub i)).measure_lt_top.ne)]
    exact measureReal_mono hEW hWb.measure_lt_top.ne
  have herror (i : J) : (∫ ω, |X i ω-Y i ω| ∂P) ≤ C*k*volume.real (E i) := by
    have H := full_spatial_projection_error (E := E i) (U := U i) (g := fun _ => k) hN ha ha2 hd hβ.le ht hL.le (hE i) (hUs i)
      (fun _ hx => spatialBlockCore_ball_subset_cell hx.2) measurable_const (integrableOn_const (hWb.subset (hsub i)).measure_lt_top.ne)
    change (∫ ω, |X i ω - Y i ω| ∂P) ≤ C * (∫ x in E i, |k|) at H
    rw [abs_of_nonneg hk,setIntegral_const,smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have partition : volume.real D + ∑ i, volume.real (E i) = volume.real W := by
    rw [hD,measureReal_sdiff hEW (MeasurableSet.iUnion hE) hWb.measure_lt_top.ne,
      measureReal_iUnion_fintype hdE hE (fun i => (hWb.subset (hsub i)).measure_lt_top.ne)]
    ring
  have hsumE : (∑ i, ∫ ω, |X i ω-Y i ω| ∂P) ≤ C*k*(∑ i,volume.real (E i)) := by
    exact (Finset.sum_le_sum fun i _ => herror i).trans_eq (Finset.mul_sum ..).symm
  have hrem : (∫ ω, |Z ω-∑ i,X i ω| ∂P) = ∫ ω, |∫ x in D, F ω x| ∂P := by
    apply integral_congr_ae
    filter_upwards [hUprod.prod_left_ae,hprod.prod_left_ae] with ω hω hf
    have hw : Z ω = ∫ x in W, F ω x := by
      unfold Z fullWindowAverage F
      rw [integral_const_mul]
      change k*((∫ x, uStar α β (N ω) (t,x) ∂boxMeasure d R)-(boxMeasure d R).real univ) = k*∫ x, uStar α β (N ω) (t,x)-1 ∂boxMeasure d R
      rw [integral_sub (f := fun x => uStar α β (N ω) (t,x)) (g := fun _ => (1:ℝ)) hω (integrable_const _),integral_const,smul_eq_mul,mul_one]
    have hFW : IntegrableOn (F ω) W volume := hf
    rw [hw,hD,setIntegral_sdiff (MeasurableSet.iUnion hE) hFW hEW,integral_iUnion_fintype hE hdE (fun i => hFW.mono_set (hsub i))]
    rfl
  have hthin := full_thin_set_bound_of_moment (E := D) (g := fun _ => k) hN ha ha2 hd hβ.le ht hL hq (hqa.trans ha2).le hM hInt hMom
    (measurableSet_spatialBlockCorridor ..) (isBounded_spatialBlockCorridor ..) measurable_const hk (fun _ => (abs_of_nonneg hk).le)
  have hthin' : (∫ ω, |∫ x in D, F ω x| ∂P) ≤ C*k*volume.real D + T*k*(volume.real D)^(1/q) := by
    simpa only [F,C,T,abs_of_nonneg hk,setIntegral_const,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hthin
  have hv := Real.rpow_le_rpow (measureReal_nonneg (μ := volume) (s := D)) (volume_spatialBlockCorridor_le hL hLb hbR) (one_div_nonneg.mpr hq0.le)
  rw [hrem]
  calc
    _ ≤ T*k*(2*(d:ℝ)*4^d*R^d*L/b)^(1/q)+2*(C*k*volume.real W) := by
      linarith only [hthin',hsumE,mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hk),congrArg ((C*k)*·) partition,mul_le_mul_of_nonneg_left hv (mul_nonneg hT hk)]
    _ = _ := by rw [hmass]; dsimp [C,k,T]; ring

/-- The coarser finite-radius bound used in the original scale reduction. -/
theorem wassersteinOne_spatialIndependentSumLaw_of_moment {M : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hβ : 0<β) (hM : 0≤M) (hq : 1<q) (hqa : q<α)
    (hInt : ∀ x, Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P)
    (hMom : ∀ x, (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ M) (hL : 0<L) (hLb : 4*L≤b) (hbR : b≤R) :
    wassersteinOne (fullWindowLaw N P α β R t) (spatialIndependentSumLaw N P α β t R b L) ≤
      ENNReal.ofReal ((R^(-(d:ℝ)/α)/β) *
        (12*(d:ℝ)*Real.exp (-(L^2)/(2*t))*(2*R)^d +
         2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*L^((d:ℝ)*(1-1/q))*
           (2*(d:ℝ)*4^d*R^d*L/b)^(1/q))) := by
  have hb : 0 < b := by linarith
  have hR : 0 < R := hb.trans_le hbR
  apply (wassersteinOne_spatialIndependentSumLaw_of_moment_sharp hN ha ha2 hd ht hβ hM hq hqa hInt hMom hL hLb hbR).trans
  apply ENNReal.ofReal_le_ofReal
  gcongr; norm_num

end StablePAM
