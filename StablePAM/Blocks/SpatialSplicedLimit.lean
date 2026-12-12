import StablePAM.Blocks.SpatialBlockReduction
import StablePAM.Blocks.SpatialSplicedError

/-! The mesh and cutoff scales for the common-noise independent-block
approximation in Lemma 5.7. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace StablePAM
open SectionFour

/-- The error estimate at a finite radius implies convergence after the
manuscript's choices of the block width and of the localization radius. -/
theorem tendsto_zero_of_spatialSpliced_error_bound {ι : Type*} {l : Filter ι} {d : ℕ}
    {α q φ t M : ℝ} {β R E : ι → ℝ} (hdim : 0<d) (ha : 0<α) (hq : 0<q) (ht : 0<t)
    (hφ : (d:ℝ)*(1-q/α)<φ) (hM : 0≤M)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ i in l, 0<β i)
    (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i))
    (he : ∀ᶠ i in l, 0≤E i)
    (hest : ∀ᶠ i in l, E i ≤ (R i^(-(d:ℝ)/α)/β i) *
      (12*(d:ℝ)*Real.exp (-(spatialBlockRadius d t (R i))^2/(2*t))*(2*R i)^d +
       2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*(spatialBlockRadius d t (R i))^((d:ℝ)*(1-1/q))*
         (2*(d:ℝ)*4^d*(R i)^d*(spatialBlockRadius d t (R i))/(R i)^φ)^(1/q))) :
    Tendsto E l (𝓝 0) := by
  have hlim := (spatialBlockScale_errors (M := M) hdim ha hq ht hφ hM).comp hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim he
  filter_upwards [hR.eventually_gt_atTop 1,hβ,hbudget,hest] with i hRi hb hBud hh
  apply hh.trans
  have hr := zero_lt_one.trans hRi
  have hL : 0≤spatialBlockRadius d t (R i) := Real.sqrt_nonneg _
  dsimp only [Function.comp_apply]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_coupling_le_log ha hb hRi hBud) (Real.rpow_nonneg hr.le _)

/-- Lemma 5.7. On the same probability space as each full window, take block
noises that coincide with its noise on their retained cells. Their normalized
block sum approximates the full window in expected absolute error. The
probability space can vary between radii. -/
theorem tendsto_integral_abs_spatialSpliced_error {ι : Type*} {l : Filter ι} {d : ℕ}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {α q φ t B : ℝ} {β R : ι → ℝ} {N : ∀ i, Kernel (Ω i) (Atom (Fin d → ℝ))}
    [∀ i, IsSFiniteKernel (N i)]
    (N' : ∀ i, ↥(spatialBlockIndices d (R i) ((R i)^φ)) → Kernel (Ω i) (Atom (Fin d → ℝ)))
    [∀ i k, IsSFiniteKernel (N' i k)]
    (hN : ∀ i, SatisfiesMecke (N i) (P i) (intensity d α))
    (hN' : ∀ᶠ i in l, ∀ k, SatisfiesMecke (N' i k) (P i) (intensity d α))
    (hagree : ∀ᶠ i in l, ∀ k, ∀ᵐ ω ∂P i,
      (N i ω).restrict (spatialAtomSet (spatialBlockOpenCell ((R i)^φ) k.val)) =
        (N' i k ω).restrict (spatialAtomSet (spatialBlockOpenCell ((R i)^φ) k.val)))
    (hdim : 0<d) (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hq : 1<q) (hqa : q<α) (hφ : (d:ℝ)*(1-q/α)<φ) (hφ1 : φ≤1)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ i in l, 0<β i ∧ β i≤B)
    (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i)) :
    Tendsto (fun i => ∫ ω, |fullWindowAverage α (β i) (R i) t (N i ω) -
      ∑ k, spatialBlockMass (N' i k) α (β i) t (R i) ((R i)^φ) (spatialBlockRadius d t (R i)) k.val ω| ∂P i)
      l (𝓝 0) := by
  let M := 1+8*Real.exp (levelRate d α B 1 (upperExponent d α) q*t)
  have hM : 0≤M := by dsimp [M]; positivity
  have ha0 := zero_lt_one.trans ha
  have hφ0 : 0<φ := lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr hdim) (sub_pos.mpr ((div_lt_one ha0).mpr hqa))) hφ.le
  apply tendsto_zero_of_spatialSpliced_error_bound hdim ha0 (zero_lt_one.trans hq) ht hφ hM hR
    (hβ.mono fun _ h => h.1) hbudget (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [hβ,hN',hagree,hR.eventually (spatialBlockScale_geometry hdim ht hφ0 hφ1)] with i hi hm he hg
  have hmoment := uStar_centered_q_moment_bounded (hN i) ha ha2 hd hi.1.le hi.2 ht.le hq hqa
  exact integral_abs_spatialSpliced_error_of_moment (N' i) (hN i) hm he ha ha2 hd ht hi.1 hM hq hqa
    (fun x => (hmoment x).1) (fun x => (hmoment x).2) hg.1 hg.2.1 hg.2.2

end StablePAM
