import StablePAM.Blocks.SpatialSplicedNoise
import StablePAM.Blocks.SpatialSplicedLaws
import StablePAM.Blocks.SpatialSplicedMoment
import StablePAM.Blocks.SpatialSplicedLimit
import StablePAM.Solution.PredictableField
import StablePAM.Blocks.SpatialBlockTails

/-! The noise coupling in Proposition 5.5 and Lemma 5.7. All radii use the same
original sample and the same family of auxiliary samples indexed by the integer lattice. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM
open SectionFour

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β B q t R b L : ℝ}

/-- The full noise driving the solution for block `j`. -/
noncomputable abbrev spatialBlockNoise (N : Kernel Ω (Atom (Fin d → ℝ))) (b : ℝ) (j : Fin d → ℤ) :=
  spatialSplicedNoise N (fun k => spatialAtomSet (spatialBlockOpenCell b k))
    (fun k => measurableSet_spatialAtomSet (measurableSet_spatialBlockOpenCell b k)) j

/-- The actual resampled sum over the manuscript's occupied blocks. -/
noncomputable def spatialSplicedBlockSum (N : Kernel Ω (Atom (Fin d → ℝ))) (α β t R b L : ℝ)
    (ω : Ω × ((Fin d → ℤ) → Ω)) : ℝ :=
  ∑ k ∈ spatialOccupiedBlocks d R b L, spatialBlockMass (spatialBlockNoise N b k) α β t R b L k ω

theorem spatialBlockNoise_restrict (N : Kernel Ω (Atom (Fin d → ℝ))) (b : ℝ) (k : Fin d → ℤ)
    (ω : Ω × ((Fin d → ℤ) → Ω)) :
    (spatialBlockNoise N b k ω).restrict (spatialAtomSet (spatialBlockOpenCell b k)) =
    (N ω.1).restrict (spatialAtomSet (spatialBlockOpenCell b k)) :=
  spatialSplicedNoise_restrict N (fun j => spatialAtomSet (spatialBlockOpenCell b j)) _ k ω

/-- Outside the open cube, including its faces, each site uses its own auxiliary sample. -/
theorem spatialBlockNoise_restrict_compl (N : Kernel Ω (Atom (Fin d → ℝ))) (b : ℝ) (k : Fin d → ℤ)
    (ω : Ω × ((Fin d → ℤ) → Ω)) :
    (spatialBlockNoise N b k ω).restrict (spatialAtomSet (spatialBlockOpenCell b k))ᶜ =
    (N (ω.2 k)).restrict (spatialAtomSet (spatialBlockOpenCell b k))ᶜ := by
  have hm := measurableSet_spatialAtomSet (measurableSet_spatialBlockOpenCell b k)
  simp [spatialBlockNoise, spatialSplicedNoise_apply, Measure.restrict_add, Measure.restrict_restrict hm.compl]

theorem satisfiesMecke_spatialBlockNoise (hN : SatisfiesMecke N P (intensity d α)) (b : ℝ) (j : Fin d → ℤ) :
    SatisfiesMecke (spatialBlockNoise N b j) (spatialSpliceLaw (Fin d → ℤ) P) (intensity d α) :=
  satisfiesMecke_spatialSplicedNoise hN _ _ j

theorem iIndepFun_spatialBlockNoise (hN : SatisfiesMecke N P (intensity d α)) (hb : 0 < b) :
    iIndepFun (fun j ω => spatialBlockNoise N b j ω) (spatialSpliceLaw (Fin d → ℤ) P) := by
  apply iIndepFun_spatialSplicedNoise hN
  intro i j hij
  have h := (pairwiseDisjoint_spatialBlockOpenCell (d := d) hb hij).preimage
    (fun p : Atom (Fin d → ℝ) => p.2.1)
  exact (congrArg (intensity d α) h.inter_eq).trans (measure_empty)

/-- Proposition 5.5, field laws. Every resampled solution has the full space-time
law of the original solution and the resampled fields are mutually independent. -/
theorem spatialBlockNoise_solution_laws (hN : SatisfiesMecke N P (intensity d α)) (hb : 0 < b) :
    iIndepFun (fun j ω p => uStar α β (spatialBlockNoise N b j ω) p) (spatialSpliceLaw (Fin d → ℤ) P) ∧
      ∀ j, (spatialSpliceLaw (Fin d → ℤ) P).map (fun ω p => uStar α β (spatialBlockNoise N b j ω) p) =
        P.map (fun ω p => uStar α β (N ω) p) :=
  ⟨iIndepFun_solutionField _ (iIndepFun_spatialBlockNoise hN hb),
   fun j => map_solutionField_eq_of_mecke (satisfiesMecke_spatialBlockNoise hN b j) hN⟩

/-- The same independence and equality in law hold for the predictable versions
at all nonnegative times and spatial points. -/
theorem spatialBlockNoise_predictableSolution_laws (hN : SatisfiesMecke N P (intensity d α)) (hb : 0 < b) :
    iIndepFun (fun j ω (p : ℝ≥0 × (Fin d → ℝ)) => predictableSolution α β (spatialBlockNoise N b j) (p.1,ω) p.2)
      (spatialSpliceLaw (Fin d → ℤ) P) ∧
    ∀ j, (spatialSpliceLaw (Fin d → ℤ) P).map
      (fun ω (p : ℝ≥0 × (Fin d → ℝ)) => predictableSolution α β (spatialBlockNoise N b j) (p.1,ω) p.2) =
      P.map (fun ω (p : ℝ≥0 × (Fin d → ℝ)) => predictableSolution α β N (p.1,ω) p.2) := by
  let F (m : Measure (Atom (Fin d → ℝ))) (p : ℝ≥0 × (Fin d → ℝ)) := uStar α β m ((p.1:ℝ),p.2)
  have mF : Measurable F := Measurable.of_eval fun _ =>
    (measurable_uStar α β).comp (measurable_const.prodMk measurable_id)
  have he (j : Fin d → ℤ) : (fun ω => F (spatialBlockNoise N b j ω)) =ᵐ[spatialSpliceLaw (Fin d → ℤ) P]
      (fun ω (p : ℝ≥0 × (Fin d → ℝ)) => predictableSolution α β (spatialBlockNoise N b j) (p.1,ω) p.2) := by
    filter_upwards [ae_predictableSolution_eq_uStar (β := β) (satisfiesMecke_spatialBlockNoise hN b j)] with ω hω
    exact funext fun p => (hω p.1 p.2).symm
  refine ⟨((iIndepFun_spatialBlockNoise hN hb).comp (fun _ => F) (fun _ => mF)).congr he, fun j => ?_⟩
  apply (Measure.map_congr (he j)).symm.trans
  apply (map_comp_eq_of_satisfiesMecke (satisfiesMecke_spatialBlockNoise hN b j) hN mF).trans
  apply Measure.map_congr
  filter_upwards [ae_predictableSolution_eq_uStar (β := β) hN] with ω hω
  exact funext fun p => (hω p.1 p.2).symm

theorem map_spatialSplicedBlockSum (hN : SatisfiesMecke N P (intensity d α)) (hb : 0 < b) :
    (spatialSpliceLaw (Fin d → ℤ) P).map (spatialSplicedBlockSum N α β t R b L) =
      spatialIndependentSumLaw N P α β t R b L :=
  map_spatialOccupiedBlockSum _ hN (satisfiesMecke_spatialBlockNoise hN b) (iIndepFun_spatialBlockNoise hN hb)

/-- The manuscript's `c′_q`, using the supremum of the actual centered moments
on the original probability space. Proposition 5.5 takes `B = 1`. -/
noncomputable def spatialSplicedCorridorConstant (d : ℕ) (q M : ℝ) : ℝ :=
  2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*(2*(d:ℝ)*4^d)^(1/q)

private lemma corridor_factor (d : ℕ) {L R b q : ℝ} (hL : 0 < L) (hR : 0 < R) (hb : 0 < b) (hq : 0 < q) :
    L^((d:ℝ)*(1-1/q))*(2*(d:ℝ)*4^d*R^d*L/b)^(1/q) =
    (2*(d:ℝ)*4^d)^(1/q)*(R^d*L^(1+(d:ℝ)*(q-1))/b)^(1/q) := by
  let A := 2*(d:ℝ)*4^d
  have hA : 0 ≤ A := by dsimp [A]; positivity
  change _ * (A*R^d*L/b)^(1/q) = A^(1/q)*_
  rw [Real.div_rpow (by positivity) hb.le, Real.mul_rpow (by positivity) hL.le,
      Real.mul_rpow hA (pow_nonneg hR.le _),
      Real.div_rpow (by positivity) hb.le, Real.mul_rpow (pow_nonneg hR.le _) (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul hL.le]
  have he : (1+(d:ℝ)*(q-1))*(1/q) = d*(1-1/q)+1/q := by field_simp; ring
  rw [he, Real.rpow_add hL]
  ring

/-- The common-space error is an integrable random variable at every radius. -/
theorem integrable_spatialSplicedBlockSum_error (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) :
    Integrable (fun ω => |fullWindowAverage α β R t (N ω.1) - spatialSplicedBlockSum N α β t R b L ω|)
      (spatialSpliceLaw (Fin d → ℤ) P) := by
  have hO := satisfiesMecke_spatialSpliceOriginal (Fin d → ℤ) hN
  apply Integrable.abs
  apply Integrable.sub (integrable_fullWindowAverage hO ha ha2 hd hβ ht)
  exact integrable_finsetSum _ (fun k _ => integrable_spatialBlockMass (satisfiesMecke_spatialBlockNoise hN b k)
    ha ha2 hd hβ ht k)

/-- Proposition 5.5 with its displayed Gaussian coefficient and actual occupied block sum.
The bound holds throughout every bounded positive coupling interval. -/
theorem spatialSplicedBlocks_finite_error (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hβ : 0<β) (hB : β≤B) (hq : 1<q) (hqa : q<α) (hL : 0<L) (hLb : 4*L≤b) (hbR : b≤R) :
    (β*R^((d:ℝ)/α)) * (∫ ω, |fullWindowAverage α β R t (N ω.1) - spatialSplicedBlockSum N α β t R b L ω|
      ∂spatialSpliceLaw (Fin d → ℤ) P) ≤
      (2:ℝ)^(d+3)*d*R^d*Real.exp (-(L^2)/(2*t)) +
      spatialSplicedCorridorConstant d q (spatialSplicedMomentSup N P α B q t)*(R^d*L^(1+(d:ℝ)*(q-1))/b)^(1/q) := by
  have hb : 0 < b := by linarith
  have hR := hb.trans_le hbR
  let J := Fin d → ℤ
  let O : Kernel (Ω × (J → Ω)) (Atom (Fin d → ℝ)) := N.comap Prod.fst measurable_fst
  have hO := satisfiesMecke_spatialSpliceOriginal J hN
  let M := spatialSplicedMomentSup N P α B q t
  have hM : 0 ≤ M := spatialSplicedMomentSup_nonneg hN ha ha2 hd (hβ.trans_le hB) ht.le hq hqa
  have hmom (x : Fin d → ℝ) : (∫ ω, |uStar α β (O ω) (t,x)-1|^q ∂spatialSpliceLaw J P) ≤ M := by
    change (∫ ω : Ω × (J → Ω), (fun u : Ω => |uStar α β (N u) (t,x)-1|^q) ω.1
      ∂P.prod (Measure.infinitePi (fun _ : J => P))) ≤ M
    rw [integral_fun_fst (μ := P) (ν := Measure.infinitePi (fun _ : J => P)) (fun u : Ω => |uStar α β (N u) (t,x)-1|^q)]
    simpa using integral_abs_uStar_rpow_le_spatialSplicedMomentSup hN ha ha2 hd hβ hB ht.le hq hqa x
  have hm := uStar_centered_q_moment_bounded hO ha ha2 hd hβ.le hB ht.le hq hqa
  have H := integral_abs_spatialSpliced_error_of_moment_sharp (fun i => spatialBlockNoise N b i.val)
    (N := O) (R := R) (b := b) (t := t) hO (fun i => satisfiesMecke_spatialBlockNoise hN b i.val)
    (fun i => Eventually.of_forall fun ω => (spatialBlockNoise_restrict N b i.val ω).symm)
    ha ha2 hd ht hβ hM hq hqa (fun x => (hm x).1) hmom hL hLb hbR
  simp_rw [spatialSplicedBlockSum, sum_spatialBlockMass_occupied]
  have hn : (β*R^((d:ℝ)/α))*(R^(-(d:ℝ)/α)/β) = 1 := by
    rw [neg_div, Real.rpow_neg hR.le]
    field_simp
  have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ β*R^((d:ℝ)/α) by positivity)
  rw [← mul_assoc, hn, one_mul] at H'
  apply H'.trans
  apply add_le_add
  · rw [mul_pow, pow_add]
    nlinarith only [mul_nonneg (show 0 ≤ (d:ℝ)*Real.exp (-(L^2)/(2*t)) by positivity)
      (show 0 ≤ (2:ℝ)^d*R^d by positivity)]
  · apply le_of_eq
    unfold spatialSplicedCorridorConstant
    dsimp only [M]
    rw [mul_assoc (_*_*_), corridor_factor d hL hR hb (zero_lt_one.trans hq)]
    ring

/-- Lemma 5.7 on a single product extension. The first coordinate carries the original
noise at every radius and the lattice coordinates supply the exterior configurations. -/
theorem tendsto_spatialSplicedBlockSum_error {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {φ : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hq : 1<q) (hqa : q<α)
    (hφ : (d:ℝ)*(1-q/α)<φ) (hφ1 : φ≤1) (hR : Tendsto R l atTop)
    (hβ : ∀ᶠ i in l, 0<β i ∧ β i≤B) (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i)) :
    Tendsto (fun i => ∫ ω, |fullWindowAverage α (β i) (R i) t (N ω.1) -
      spatialSplicedBlockSum N α (β i) t (R i) ((R i)^φ) (spatialBlockRadius d t (R i)) ω|
      ∂spatialSpliceLaw (Fin d → ℤ) P) l (𝓝 0) := by
  simp_rw [spatialSplicedBlockSum, sum_spatialBlockMass_occupied]
  apply tendsto_integral_abs_spatialSpliced_error (N := fun _ => N.comap Prod.fst measurable_fst)
    (fun i k => spatialBlockNoise N ((R i)^φ) k.val) (fun _ => satisfiesMecke_spatialSpliceOriginal _ hN)
    _ _ hdim ha ha2 hd ht hq hqa hφ hφ1 hR hβ hbudget
  · exact Eventually.of_forall fun i k => satisfiesMecke_spatialBlockNoise hN _ _
  · exact Eventually.of_forall fun i k => Eventually.of_forall fun ω => (spatialBlockNoise_restrict N _ k.val ω).symm

/-- Each resampled block vanishes in first mean, uniformly over the lattice,
under the manuscript's upper bound on the block exponent. -/
theorem spatialSplicedBlockMass_uniform_L1 {ι : Type*} {l : Filter ι} {β R : ι → ℝ} {φ : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hφ : φ<1/α) (hR : Tendsto R l atTop)
    (hβ : ∀ᶠ i in l, 0<β i) (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in l, ∀ k : Fin d → ℤ, (∫ ω,
      |spatialBlockMass (spatialBlockNoise N ((R n)^φ) k) α (β n) t (R n) ((R n)^φ)
        (spatialBlockRadius d t (R n)) k ω| ∂spatialSpliceLaw (Fin d → ℤ) P) < ε := by
  have ha0 := zero_lt_one.trans ha
  have hneg : -(d:ℝ)/α+φ*d<0 := by
    have h := mul_lt_mul_of_pos_right hφ (Nat.cast_pos.mpr hdim : 0<(d:ℝ))
    linarith only [h,show (1/α)*(d:ℝ)=d/α by ring,show -(d:ℝ)/α=-(d/α) by ring]
  have hlim := ((tendsto_rpow_mul_log_rpow hneg (1/α)).const_mul 2).comp hR
  filter_upwards [hβ,hbudget,hR.eventually_gt_atTop 1,hlim.eventually (gt_mem_nhds
    (by simpa only [mul_zero] using hε : (2:ℝ)*0<ε))] with n hb hrate hR' hh k
  have hr := zero_lt_one.trans hR'
  have H := integral_abs_spatialBlockMass_le (L := spatialBlockRadius d t (R n)) (satisfiesMecke_spatialBlockNoise hN ((R n)^φ) k)
    ha ha2 hd hb ht hr (Real.rpow_pos_of_pos hr φ) (Real.sqrt_nonneg _) k
  apply lt_of_le_of_lt (H.trans ?_) hh
  change 2*((R n)^(-(d:ℝ)/α)/β n)*((R n)^φ)^d ≤ 2*((R n)^(-(d:ℝ)/α+φ*d)*(Real.log (R n))^(1/α))
  rw [Real.rpow_add hr,Real.rpow_mul hr.le,Real.rpow_natCast,div_eq_mul_inv _ (β n)]
  convert mul_le_mul_of_nonneg_left (inv_coupling_le_log ha0 hb hR' hrate)
    (show 0≤2*(R n)^(-(d:ℝ)/α)*((R n)^φ)^d by positivity) using 1 <;> ring

end StablePAM
