import StablePAM.Blocks.SpatialPairCounting
import StablePAM.Blocks.SpatialPairScales
import StablePAM.Blocks.SpatialBlockObstruction

/-! Aggregate tail divergence from the local two-mark event in a single unit cell. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace StablePAM
open SectionFour

/-- The counting and Bonferroni step of the many-large-blocks proposition. Here W
can be the true normalized full-field mass. The only probabilistic input is a
one-block bound with the actual raw two-mark probability. -/
theorem tendsto_spatialBlockTails_of_local_bonferroni {ι : Type*} {l : Filter ι} {d : ℕ}
    {α t B σ φ θ : ℝ} {R β : ι → ℝ} {pTail : ι → (Fin d → ℤ) → ℝ}
    (hd : 0<d) (ha : 0<α) (ht : 0<t) (hσ : 1≤σ) (hθ : 0<θ) (hφ : 0<φ) (hφ1 : φ<1)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : Tendsto (fun n => comparisonRate α (β n) (R n)) l atTop)
    (htail : ∀ n k, 0≤pTail n k)
    (hblock : ∀ᶠ n in l, ∀ k ∈ spatialFullBlocks d (R n) ((R n)^φ),
      let m : ℝ := (spatialUnitCells ((R n)^φ) (spatialBlockRadius d t (R n)) k).card
      let p := spatialRawPairProbability d α (β n) t (R n) σ
      m*(θ*p)-(m*p)^2/2 ≤ pTail n k) :
    Tendsto (fun n => ∑ k∈spatialBlockIndices d (R n) ((R n)^φ), pTail n k) l atTop := by
  classical
  let p n := spatialRawPairProbability d α (β n) t (R n) σ
  let m (n : ι) (k : Fin d → ℤ) : ℝ := (spatialUnitCells ((R n)^φ) (spatialBlockRadius d t (R n)) k).card
  let rate n := comparisonRate α (β n) (R n)
  obtain ⟨c,C,hc,hC,hP⟩ := spatialRawPairProbability_bounds hd ha ht hσ hR hβ (hbudget.eventually_ge_atTop 1)
  have hg := hR.eventually (spatialPair_grid_bounds hd ht hφ hφ1)
  have hcollision := ((spatialPair_block_fraction_tendsto hd hφ1).const_mul C).comp hR
  have ha' : 0 < θ*c/(2*(2:ℝ)^d) := by positivity
  apply tendsto_atTop_mono' l _ (hbudget.const_mul_atTop ha')
  filter_upwards [hblock,hP,hg,hR.eventually_gt_atTop 1,hbudget.eventually_ge_atTop 1,
    hcollision.eventually (gt_mem_nhds (by simpa using hθ : C*0<θ))] with n hbound hp hcount hR' hb hcol
  have hr := zero_lt_one.trans hR'
  let full := spatialFullBlocks d (R n) ((R n)^φ)
  have hrate : 0≤rate n := zero_le_one.trans hb
  have hpn : 0≤p n := le_trans (by positivity : 0≤c*rate n/(R n)^d) hp.1
  have hmc (k) : m n k*p n ≤ θ := by
    apply (mul_le_mul (hcount.2 k) hp.2 hpn (by positivity)).trans
    change C*(((R n)^φ)^d*log (R n)/(R n)^d)<θ at hcol
    linarith only [hcol,show ((R n)^φ)^d*(C*log (R n)/(R n)^d)=C*(((R n)^φ)^d*log (R n)/(R n)^d) by ring]
  have hlo (k) (hk : k∈full) : θ*p n/2*m n k ≤ pTail n k := by
    have hm : 0≤m n k := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right (hmc k) (mul_nonneg hm hpn)
    exact (show θ*p n/2*m n k ≤ m n k*(θ*p n)-(m n k*p n)^2/2 by nlinarith only [hh]).trans (hbound k hk)
  have hsum := Finset.sum_le_sum hlo
  rw [←Finset.mul_sum] at hsum
  have h₂ := mul_le_mul_of_nonneg_left hcount.1 (show 0≤θ*p n/2 by positivity)
  change θ*c/(2*2^d)*rate n ≤ _
  calc
    _ = θ/2*(c*rate n/(R n)^d)*(R n/2)^d := by rw [div_pow]; field_simp
    _ ≤ θ/2*p n*(R n/2)^d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1 (by positivity)) (by positivity)
    _ ≤ θ*p n/2*∑ k∈full,m n k := by linarith only [h₂,show θ/2*p n*(R n/2)^d=θ*p n/2*(R n/2)^d by ring]
    _ ≤ _ := hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg (spatialFullBlocks_subset_indices ..) (fun k _ _ => htail n k))

/-- Sufficient local certificate in a complete block. Each admissible unit cell has
a raw event and a qualified subevent. Distinct raw events are pairwise independent,
and one qualified cell forces the full block to exceed the target almost surely. -/
def SpatialPairBlockCertificate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (cells : Finset (Fin d → ℤ)) (W : Ω → ℝ) (z θ p : ℝ) : Prop :=
  ∃ G H : (Fin d → ℤ) → Set Ω, (∀ i∈cells, MeasurableSet (G i)) ∧
    (∀ i∈cells, G i ⊆ H i) ∧ (∀ i∈cells, ∀ j∈cells, i≠j → IndepSet (H i) (H j) P) ∧
    (∀ i∈cells, ∀ᵐ ω ∂P, ω∈G i → z<W ω) ∧ (∀ i∈cells, θ*p≤P.real (G i)) ∧ (∀ i∈cells, P.real (H i)≤p)

theorem tendsto_spatialBlockTails_of_cell_events {ι : Type*} {l : Filter ι} {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α t B σ φ θ z : ℝ} {R β : ι → ℝ}
    (hd : 0<d) (ha : 0<α) (ht : 0<t) (hσ : 1≤σ) (hθ : 0<θ) (hφ : 0<φ) (hφ1 : φ<1)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : Tendsto (fun n => comparisonRate α (β n) (R n)) l atTop)
    (hcell : ∀ᶠ n in l, ∀ k ∈ spatialFullBlocks d (R n) ((R n)^φ),
      SpatialPairBlockCertificate P (spatialUnitCells ((R n)^φ) (spatialBlockRadius d t (R n)) k)
        (spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) k)
        z θ (spatialRawPairProbability d α (β n) t (R n) σ)) :
    Tendsto (fun n => ∑ k∈spatialBlockIndices d (R n) ((R n)^φ),
      P.real {ω | z<spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) k ω}) l atTop := by
  apply tendsto_spatialBlockTails_of_local_bonferroni hd ha ht hσ hθ hφ hφ1 hR hβ hbudget (fun _ _ => measureReal_nonneg)
  filter_upwards [hcell] with n h k hk
  obtain ⟨G,H,hm,hsub,hind,hforce,hlo,hhi⟩ := h k hk
  exact block_tail_lower_of_good_cells_ae _ G H (measurable_spatialBlockMass (N := N) (α := α) (β := β n) (t := t)
    (R := R n) (b := (R n)^φ) (L := spatialBlockRadius d t (R n)) k) hm hsub hind hforce hlo hhi

end StablePAM
