import StablePAM.Blocks.SpatialBlockCounting
import StablePAM.Blocks.SpatialBlockScales
import StablePAM.Blocks.BlockEventTails

/-! Quantitative counting and collision bounds for the increasing block mesh. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology
namespace StablePAM

/-- Once the mesh is large, the accepted cells have uniformly positive volume density
and each complete block still contains at most its volume in unit cells. -/
theorem spatialPair_grid_bounds {d : ℕ} {t φ : ℝ} (hd : 0<d) (ht : 0<t) (hφ : 0<φ) (hφ1 : φ<1) :
    ∀ᶠ R : ℝ in atTop,
      (R/2)^d ≤ ∑ k∈spatialFullBlocks d R (R^φ), ((spatialUnitCells (R^φ) (spatialBlockRadius d t R) k).card:ℝ) ∧
      ∀ k : Fin d → ℤ, ((spatialUnitCells (R^φ) (spatialBlockRadius d t R) k).card:ℝ) ≤ (R^φ)^d := by
  have hgeom := spatialBlockScale_geometry hd (mul_pos (by norm_num : 0<(16:ℝ)) ht) hφ hφ1.le
  filter_upwards [hgeom,eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hφ).eventually_ge_atTop 8,
    (tendsto_rpow_atTop (sub_pos.mpr hφ1)).eventually_ge_atTop 2] with R hg hR hbig hratio
  let b := R^φ
  let L := spatialBlockRadius d t R
  have hr := zero_lt_one.trans hR
  have hb : 0<b := Real.rpow_pos_of_pos hr φ
  have hl : 0≤L := sqrt_nonneg _
  have hscale : spatialBlockRadius d (16*t) R = 4*L := by
    dsimp [spatialBlockRadius,L]
    rw [show 2*(16*t)*d*log R=16*(2*t*d*log R) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]; norm_num
  have hratio' : 2≤R/b := by rw [Real.rpow_sub hr,Real.rpow_one] at hratio; exact hratio
  have h3 : 16*L≤b := by simpa only [hscale,←mul_assoc,show (4:ℝ)*4=16 by norm_num] using hg.2.1
  have h4 : 4*L+2≤b/2 := by change 8≤b at hbig; linarith
  have h5 : 4*L+2≤b := h4.trans (by linarith)
  refine ⟨?_, fun k => (card_spatialUnitCells_bounds hl h5 k).2⟩
  have H := sum_spatialUnitCells_lower (d := d) (R := R) hl h5 hg.2.2
  apply le_trans _ H
  have hx : R/b≤2*R/b-2 := by linarith only [hratio',show 2*R/b=2*(R/b) by ring]
  have hy : b/2 ≤ b-4*L-2 := by linarith
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    R/2 = (R/b)*(b/2) := by field_simp
    _ ≤ _ := mul_le_mul hx hy (by positivity) (by linarith only [hx,div_nonneg hr.le hb.le])

theorem spatialPair_block_fraction_tendsto {d : ℕ} {φ : ℝ} (hd : 0<d) (hφ : φ<1) :
    Tendsto (fun R : ℝ => (R^φ)^d*log R/R^d) atTop (𝓝 0) := by
  have ha : φ*d-(d:ℝ)<0 := by have h := mul_lt_mul_of_pos_right hφ (Nat.cast_pos.mpr hd : 0<(d:ℝ)); linarith
  apply (tendsto_rpow_mul_log_rpow ha 1).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  rw [Real.rpow_sub hr,Real.rpow_mul hr.le,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_one]; ring

/-- A version of the cell Bonferroni estimate allowing the field domination to hold
almost surely. -/
theorem block_tail_lower_of_good_cells_ae {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (A B : ι → Set Ω) {W : Ω → ℝ} {z p θ : ℝ}
    (hW : Measurable W) (hm : ∀ i ∈ s, MeasurableSet (A i)) (hsub : ∀ i ∈ s, A i ⊆ B i)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i≠j → IndepSet (B i) (B j) P)
    (hforces : ∀ i ∈ s, ∀ᵐ ω ∂P, ω ∈ A i → z < W ω)
    (hlo : ∀ i ∈ s, θ ≤ P.real (A i)) (hhi : ∀ i ∈ s, P.real (B i) ≤ p) :
    (s.card:ℝ)*θ - ((s.card:ℝ)*p)^2/2 ≤ P.real {ω | z < W ω} := by
  let D := {ω | z < W ω}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hW
  apply block_tail_lower_of_good_cells s (fun i => A i ∩ D) B (fun i hi => (hm i hi).inter hD)
    (fun i hi => inter_subset_left.trans (hsub i hi)) hind (fun _ _ => inter_subset_right) _ hhi
  intro i hi
  apply (hlo i hi).trans_eq
  apply congrArg ENNReal.toReal; apply measure_congr
  filter_upwards [hforces i hi] with ω h
  exact ⟨fun ha => ⟨ha,h ha⟩,And.left⟩
end StablePAM
