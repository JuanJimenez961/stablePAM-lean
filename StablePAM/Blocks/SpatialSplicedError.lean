import StablePAM.Blocks.SpatialIndependentBlocks
import StablePAM.Blocks.SpatialNoiseLocality
import StablePAM.Blocks.SpatialSplicedGeometry

/-! Expected absolute error for spatial block noises coupled with the original solution. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal
namespace StablePAM
open WindowFubini SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t R b L q : ℝ}
attribute [local irreducible] spatialBlockIndices

set_option maxHeartbeats 1000000 in
/-- The expected absolute difference between the full average and the sum constructed on
the same space, when each replacement noise agrees with the original on its open block. -/
theorem integral_abs_spatialSpliced_error_of_moment_sharp {M : ℝ}
    (N' : ↥(spatialBlockIndices d R b) → Kernel Ω (Atom (Fin d → ℝ)))
    [∀ i, IsSFiniteKernel (N' i)] (hN : SatisfiesMecke N P (intensity d α))
    (hN' : ∀ i, SatisfiesMecke (N' i) P (intensity d α))
    (hagree : ∀ i, ∀ᵐ ω ∂P, (N ω).restrict (spatialAtomSet (spatialBlockOpenCell b i.val)) =
      (N' i ω).restrict (spatialAtomSet (spatialBlockOpenCell b i.val)))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hβ : 0<β) (hM : 0≤M) (hq : 1<q) (hqa : q<α)
    (hInt : ∀ x, Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P)
    (hMom : ∀ x, (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ M) (hL : 0<L) (hLb : 4*L≤b) (hbR : b≤R) :
    (∫ ω, |fullWindowAverage α β R t (N ω) -
      ∑ i : ↥(spatialBlockIndices d R b), spatialBlockMass (N' i) α β t R b L i.val ω| ∂P) ≤
      ((R^(-(d:ℝ)/α)/β) *
        (4*(d:ℝ)*Real.exp (-(L^2)/(2*t))*(2*R)^d +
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
  let Y (i : J) := spatialBlockMass (N' i) α β t R b L i.val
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
  have hUprod := spatial_field_integrable hN ha ha2 hd hβ.le ht.le R
  have hprod : Integrable (fun v : (Fin d → ℝ) × Ω => F v.2 v.1) ((boxMeasure d R).prod P) :=
    (hUprod.sub (integrable_const _)).const_mul _
  have hXi (i : J) : Integrable (X i) P :=
    (hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (hsub i)) le_rfl)).integral_prod_right
  have hZi : Integrable Z P := integrable_fullWindowAverage hN ha ha2 hd hβ.le ht.le
  let F' (i : J) (ω : Ω) (x : Fin d → ℝ) := k*(uStar α β (N' i ω) (t,x)-1)
  have hiF (i : J) : Integrable (fun v : (Fin d → ℝ) × Ω => F v.2 v.1) ((volume.restrict (E i)).prod P) :=
    hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (hsub i)) le_rfl)
  have hiG (i : J) : Integrable (fun v : (Fin d → ℝ) × Ω => F' i v.2 v.1) ((volume.restrict (E i)).prod P) :=
    (((spatial_field_integrable (hN' i) ha ha2 hd hβ.le ht.le R).sub (integrable_const _)).const_mul k).mono_measure
      (Measure.prod_mono (Measure.restrict_mono_set _ (hsub i)) le_rfl)
  have hYi (i : J) : Integrable (Y i) P := (hiG i).integral_prod_right
  have hsumX := integrable_finsetSum Finset.univ (fun i _ => hXi i)
  have hsumY := integrable_finsetSum Finset.univ (fun i _ => hYi i)
  have hj : (∫ ω, |Z ω-∑ i,Y i ω| ∂P) ≤
      (∫ ω, |Z ω-∑ i,X i ω| ∂P) + ∑ i, ∫ ω, |X i ω-Y i ω| ∂P := by
    have hIntAbs (i : J) : Integrable (fun ω => |X i ω-Y i ω|) P := ((hXi i).sub (hYi i)).abs
    have hIntZ : Integrable (fun ω => |Z ω-∑ i,X i ω|) P := (hZi.sub hsumX).abs
    rw [← integral_finsetSum Finset.univ (fun i _ => hIntAbs i), ← integral_add hIntZ
      (integrable_finsetSum Finset.univ (fun i _ => hIntAbs i))]
    apply integral_mono (hZi.sub hsumY).abs ((hZi.sub hsumX).abs.add
      (integrable_finsetSum Finset.univ (fun i _ => hIntAbs i)))
    intro ω
    apply (abs_sub_le (Z ω) (∑ i,X i ω) (∑ i,Y i ω)).trans
    change _ ≤ |Z ω-∑ i,X i ω| + ∑ i, |X i ω-Y i ω|
    apply add_le_add_right
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  apply hj.trans
  have hmass : volume.real W = (2*R)^d := by
    change (volume (Icc _ _)).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith)]
    simp [show R- -R=2*R by ring]
  have herror (i : J) : (∫ ω, |X i ω-Y i ω| ∂P) ≤ C*k*volume.real (E i) := by
    let H (x : Fin d → ℝ) (ω : Ω) := F ω x - F' i ω x
    have htH : Integrable (uncurry H) ((volume.restrict (E i)).prod P) := (hiF i).sub (hiG i)
    have hId : (fun ω => X i ω-Y i ω) =ᵐ[P] fun ω => ∫ x in E i, H x ω := by
      filter_upwards [(hiF i).prod_left_ae,(hiG i).prod_left_ae] with ω hf hg
      exact (integral_sub hf hg).symm
    have hefin : volume (E i) ≠ ∞ := (hWb.subset (hsub i)).measure_lt_top.ne
    let _ : IsFiniteMeasure (volume.restrict (E i)) := isFiniteMeasure_restrict.mpr hefin
    calc
      _ = ∫ ω, |∫ x in E i, H x ω| ∂P := integral_congr_ae (hId.mono fun ω e => congrArg abs e)
      _ ≤ ∫ ω, (∫ x in E i, |H x ω|) ∂P := integral_mono htH.integral_prod_right.abs
        htH.abs.integral_prod_right (fun _ => abs_integral_le_integral_abs)
      _ = ∫ x in E i, ∫ ω, |H x ω| ∂P := (integral_integral_swap (f := fun x ω => |H x ω|) htH.abs).symm
      _ ≤ ∫ _x in E i, k*C := by
        apply integral_mono_ae htH.abs.integral_prod_left (integrable_const _)
        filter_upwards [ae_restrict_mem (hE i)] with x hx
        have he (ω : Ω) : H x ω = k*(uStar α β (N ω) (t,x)-uStar α β (N' i ω) (t,x)) := by dsimp [H,F,F']; ring
        change (∫ ω, |H x ω| ∂P) ≤ k*C
        simp_rw [he,abs_mul,abs_of_nonneg hk,integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ hk
        exact integral_abs_uStar_resampling_le hN (hN' i) ha ha2 hd hβ.le ht hL.le
          (measurableSet_spatialBlockOpenCell b i.val) (spatialBlockCore_ball_subset_openCell hx.2) (hagree i)
      _ = _ := by rw [setIntegral_const,smul_eq_mul]; ring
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
    _ ≤ T*k*(2*(d:ℝ)*4^d*R^d*L/b)^(1/q)+C*k*volume.real W := by
      linarith only [hthin',hsumE,congrArg ((C*k)*·) partition,mul_le_mul_of_nonneg_left hv (mul_nonneg hT hk)]
    _ = _ := by rw [hmass]; dsimp [C,k,T]; ring

/-- The same-space expected error with the coefficient used in the block scale reduction. -/
theorem integral_abs_spatialSpliced_error_of_moment {M : ℝ}
    (N' : ↥(spatialBlockIndices d R b) → Kernel Ω (Atom (Fin d → ℝ)))
    [∀ i, IsSFiniteKernel (N' i)] (hN : SatisfiesMecke N P (intensity d α))
    (hN' : ∀ i, SatisfiesMecke (N' i) P (intensity d α))
    (hagree : ∀ i, ∀ᵐ ω ∂P, (N ω).restrict (spatialAtomSet (spatialBlockOpenCell b i.val)) =
      (N' i ω).restrict (spatialAtomSet (spatialBlockOpenCell b i.val)))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hβ : 0<β) (hM : 0≤M) (hq : 1<q) (hqa : q<α)
    (hInt : ∀ x, Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P)
    (hMom : ∀ x, (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ M) (hL : 0<L) (hLb : 4*L≤b) (hbR : b≤R) :
    (∫ ω, |fullWindowAverage α β R t (N ω) -
      ∑ i : ↥(spatialBlockIndices d R b), spatialBlockMass (N' i) α β t R b L i.val ω| ∂P) ≤
      ((R^(-(d:ℝ)/α)/β) *
        (12*(d:ℝ)*Real.exp (-(L^2)/(2*t))*(2*R)^d +
         2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*L^((d:ℝ)*(1-1/q))*
           (2*(d:ℝ)*4^d*R^d*L/b)^(1/q))) := by
  have hb : 0<b := by linarith
  have hR : 0<R := hb.trans_le hbR
  apply (integral_abs_spatialSpliced_error_of_moment_sharp N' hN hN' hagree ha ha2 hd ht hβ hM hq hqa hInt hMom hL hLb hbR).trans
  gcongr; norm_num

end StablePAM
