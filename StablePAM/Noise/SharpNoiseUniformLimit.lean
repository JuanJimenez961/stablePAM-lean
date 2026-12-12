import StablePAM.Noise.CadlagGeometricLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A deterministic common subsequence of cutoffs converges almost surely, locally uniformly in time. -/
open MeasureTheory ProbabilityTheory Set Filter Function Real
open scoped Topology ENNReal NNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α t : ℝ}

lemma sharpCutPath_mean_limit (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    {Z : Ω → ℝ} (hZ : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) Z) :
    Tendsto (fun k => ∫ ω, |sharpCutPath l u α (invLevel k) t (N ω)-Z ω| ∂P) atTop (𝓝 0) := by
  have ha : Tendsto invLevel atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hZ.cutoff_l1.comp ha)
  simp only [Function.comp_def,ENNReal.toReal_zero] at h
  apply h.congr' (.of_forall fun k => ?_)
  have hm : Measurable (fun ω => detMarkIntegral α (rectangleSharpAmplitude l u α 1 t) (Ioi (invLevel k)) (N ω) - Z ω) := (measurable_detMarkIntegral (α := α) (N := N) (measurable_rectangleSharpAmplitude (α := α) (R := 1) (t := t) l u) (measurableSet_Ioi (a := invLevel k))).sub hZ.measurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,integral_congr_ae ((ae_sharpCutPath_eq (a := invLevel k) hN l u t).mono fun ω hω =>
    congrArg (fun v => |v-Z ω|) hω),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hm.norm.aestronglyMeasurable]
  simp only [Real.eNorm_eq_ofReal_abs]

private theorem choose_sharp_cutoffs (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    (hl : l ≤ u) (ha : 1 < α) (ha2 : α < 2) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n : ℕ,
      (∫ ω, |sharpCutPath l u α (invLevel (k (n+1))) n (N ω) - sharpCutPath l u α (invLevel (k n)) n (N ω)| ∂P) ≤
      ((1/2:ℝ)^n)^2 := by
  choose Z hZ _ using fun n : ℕ => exists_rectangleSharpIntegral hN ha ha2 l u hl zero_lt_one (Nat.cast_nonneg n)
  let X := fun (k n : ℕ) ω => sharpCutPath l u α (invLevel k) n (N ω)
  let e := fun n : ℕ => ((1/2:ℝ)^n)^2/2
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have H (n : ℕ) : ∃ K,∀ k≥K, (∫ ω, |X k n ω - Z n ω| ∂P) < e n :=
    ((sharpCutPath_mean_limit hN l u (hZ n)).eventually (gt_mem_nhds (he n))).exists_forall_of_atTop
  choose K hK using H
  let k (n : ℕ) := max n (max (K n) (K (n-1)))
  refine ⟨k,tendsto_atTop_mono (fun n => le_max_left n _) tendsto_id,?_⟩
  intro n
  have hi (j) : Integrable (X j n) P := integrable_sharpCutPath hN l u hl ha (invLevel_pos j) n
  have hn (j) := (hi j).sub (hZ n).integrable
  have h1 := hK n (k n) ((le_max_left _ _).trans (le_max_right _ _))
  have h2 := hK n (k (n+1)) (by dsimp [k]; exact (le_max_right _ _).trans (le_max_right _ _))
  have hs := integral_mono ((hi (k (n+1))).sub (hi (k n))).abs ((hn (k (n+1))).abs.add (hn (k n)).abs)
    (fun ω => (abs_sub_le (X (k (n+1)) n ω) (Z n ω) (X (k n) n ω)).trans_eq (by simp only [Pi.add_apply,Pi.sub_apply,Pi.abs_apply]; rw [abs_sub_comm (Z n ω)]))
  simp only [Pi.add_apply,Pi.sub_apply,Pi.abs_apply] at hs
  rw [integral_add (f := fun ω => |X (k (n+1)) n ω-Z n ω|) (g := fun ω => |X (k n) n ω-Z n ω|) (hn _).abs (hn _).abs] at hs
  change (∫ ω, |X (k (n+1)) n ω - X (k n) n ω| ∂P) ≤ _
  dsimp only [e] at h1 h2
  linarith only [h1,h2,hs]

/-- On one event of probability one the successive path increments are geometrically small
on the expanding intervals (−∞,n]. The subsequence is deterministic. -/
theorem exists_uniform_sharpCutPath_subsequence (hN : SatisfiesMecke N P (intensity d α)) (l u : Fin d → ℝ)
    (hl : l ≤ u) (ha : 1<α) (ha2 : α<2) :
    ∃ k : ℕ → ℕ,Tendsto k atTop atTop ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,s ≤ n →
      |sharpCutPath l u α (invLevel (k (n+1))) s (N ω)-sharpCutPath l u α (invLevel (k n)) s (N ω)| ≤ (1/2:ℝ)^n := by
  classical
  obtain ⟨k,hk,hE⟩ := choose_sharp_cutoffs hN l u hl ha ha2
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let X (n : ℕ) (s : ℝ) (ω : Ω) := sharpCutPath l u α (invLevel (k n)) s (N ω)
  let e (n : ℕ) : ℝ≥0 := (2⁻¹:ℝ≥0)^n
  let A (n : ℕ) := {ω | ∃ j : ℕ, (e n:ℝ) ≤ |X (n+1) (min (n:ℝ) (q j:ℝ)) ω-X n (min (n:ℝ) (q j:ℝ)) ω|}
  have he (n : ℕ) : (e n:ℝ) = (1/2:ℝ)^n := by simp [e,one_div]
  have hab (n : ℕ) : P (A n) ≤ (e n : ℝ≥0∞) := by
    have hgrid := sharpCutPath_grid_maximal hN l u hl ha (invLevel_pos (k (n+1))) (invLevel_pos (k n))
      (Nat.cast_nonneg n) (fun j => min (n:ℝ) (q j:ℝ)) (fun _ => min_le_left _ _) (e n)
    have hsq : (e n:ℝ≥0∞)*P (A n) ≤ (e n:ℝ≥0∞)*(e n:ℝ≥0∞) := by
      apply (hgrid.trans (ENNReal.ofReal_le_ofReal (hE n))).trans_eq
      rw [←he,ENNReal.ofReal_pow (e n).coe_nonneg,ENNReal.ofReal_coe_nnreal,pow_two]
    have hn : (0 : ℝ≥0∞)<e n := by dsimp [e]; positivity
    exact (ENNReal.mul_le_mul_iff_right hn.ne' ENNReal.coe_ne_top).mp hsq
  have hsum : (∑' n,P (A n)) ≠ ∞ := ne_top_of_le_ne_top (b := (2:ℝ≥0∞)) (by norm_num) (by
    apply (ENNReal.tsum_le_tsum hab).trans_eq
    convert ENNReal.tsum_geometric_two using 1
    apply tsum_congr; intro n
    dsimp only [e]; rw [ENNReal.coe_pow,ENNReal.coe_inv (by norm_num : (2:ℝ≥0) ≠ 0),ENNReal.coe_ofNat])
  have hcad (j : ℕ) := ae_sharpCutPath_cadlag hN l u hl ha (invLevel_pos (k j))
  refine ⟨k,hk,?_⟩
  filter_upwards [ae_eventually_notMem hsum,ae_all_iff.mpr hcad] with ω hω hc
  filter_upwards [hω] with n hn
  intro s hs
  apply cadlag_le_on_rational_grid ((hc (n+1)).sub (hc n)) _ s hs
  intro r
  obtain ⟨j,rfl⟩ := hq r
  rw [←he n]
  exact le_of_lt (lt_of_not_ge (fun h => hn ⟨j,h⟩))

end StablePAM.SectionFour
