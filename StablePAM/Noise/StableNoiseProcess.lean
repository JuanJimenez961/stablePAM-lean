import StablePAM.Noise.StableNoiseIncrements
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! Centering, independent increments and continuity in first mean for the stable box process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

theorem IsDetStableIntegral.mean_zero {g : SpaceTime d → ℝ} {Z : Ω → ℝ} (hZ : IsDetStableIntegral N P α g Z)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (hg : Measurable g) (hi : Integrable g) :
    (∫ ω, Z ω ∂P)=0 := by
  let F := fun a ω => detMarkIntegral α g (Ioi a) (N ω)
  have hI : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (F a) P :=
    by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a h
      exact detMarkIntegral_integrable hg measurableSet_Ioi hN (integrable_markAmplitude hi (integrable_mark_above ha h))
  have H := tendsto_integral_of_L1' Z (F := F) hI hZ.cutoff_l1
  apply tendsto_nhds_unique H (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a ha'
  symm
  apply integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ) (G := fun w _ => markAmplitude g (Ioi a) w)
    ((measurable_markAmplitude hg measurableSet_Ioi).comp measurable_fst) (fun _ _ h => (h trivial).elim) (fun _ _ _ _ => rfl)
  simpa only [lintegral_const,measure_univ,mul_one] using (integrable_markAmplitude hi (integrable_mark_above ha ha')).2.ne

namespace SectionFour
variable (l u : Fin d → ℝ) {Z : ℝ≥0 → Ω → ℝ}

theorem rectangle_stable_independent_increments (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hl : l≤u) (hZ : ∀ t : ℝ≥0, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) (Z t)) :
    HasIndepIncrements Z P := by
  classical
  apply HasIndepIncrements.of_nat
  intro v hv _
  let r := fun j => (v j : ℝ)
  have hr : Monotone r := fun i j h => hv h
  let A := fun i => Ico (r i) (r (i+1)) ×ˢ (univ : Set ((Fin d → ℝ) × ℝ))
  have hm : ∀ j, MeasurableSet (A j) := fun _ => measurableSet_Ico.prod MeasurableSet.univ
  have hd (i j : ℕ) (hij : i≠j) : intensity d α (A i ∩ A j) = 0 := by
    suffices A i ∩ A j = ∅ by rw [this,measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    rcases lt_or_gt_of_ne hij with h|h
    · exact hp.1.1.2.not_ge ((hr h).trans hp.2.1.1)
    · exact hp.2.1.2.not_ge ((hr h).trans hp.1.1.1)
  let G := fun j => boxIncrementAmplitude l u α (r j) (r (j+1))
  let D := fun j ω => Z (v (j+1)) ω - Z (v j) ω
  have hI (j : ℕ) : IsDetStableIntegral N P α (G j) (D j) :=
    rectangle_increment_integral l u hN ha hl (v j).property (hr (Nat.le_succ _)) (hZ _) (hZ _)
  have hG (j : ℕ) : G j = ((Ioo 0 (r (j+1)) \ Ioo 0 (r j)) ×ˢ scaledRectangle l u 1).indicator (fun _ => (1:ℝ)) :=
    boxIncrementAmplitude_indicator l u (hr (Nat.le_succ _))
  have hpos (j : ℕ) : ∀ q,0≤G j q := by rw [hG j]; exact indicator_nonneg (fun _ _ => zero_le_one)
  have hs (j : ℕ) (p : Atom (Fin d → ℝ)) (hp : p∉A j) : G j (p.1,p.2.1)=0 := by
    rw [hG]
    apply indicator_of_notMem
    intro h
    exact hp ⟨⟨le_of_not_gt (fun hlt => h.1.2 ⟨h.1.1.1,hlt⟩),h.1.1.2⟩,trivial⟩
  choose F mF eF using fun j => (hI j).exists_restrict_version (measurable_boxIncrementAmplitude l u) (hpos j) (A j) (hs j)
  exact ((iIndepFun_restrict_noise hN A hm hd).comp F mF).congr eF

theorem rectangle_stable_increment_first_moment (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hl : l≤u) (hZ : ∀ t : ℝ≥0, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) (Z t)) (t s : ℝ≥0) :
    (∫ ω, |Z t ω-Z s ω| ∂P) = (stableNormalization α*(|(t:ℝ)-s| *rectangleVolume l u))^(1/α) *
      (∫ x, |x| ∂(standardStableLaw α ha ha2)) := by
  wlog hst : s ≤ t generalizing t s
  · simpa only [abs_sub_comm] using this s t (le_of_not_ge hst)
  let m := stableNormalization α*((t-s:ℝ)*rectangleVolume l u)
  have hm : 0 ≤ m := mul_nonneg (stableNormalization_pos ha ha2).le (mul_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst)) (rectangleVolume_nonneg l u hl))
  have h := rectangle_increment_law l u hN ha ha2 hl s.property (show (s:ℝ)≤t from hst) (hZ _) (hZ _)
  change P.map _ = (↑(standardStableLaw α ha ha2) : Measure ℝ).map ((m^(1/α))*·) at h
  have hi : (∫ x, |x| ∂P.map (fun ω => Z t ω-Z s ω)) = ∫ ω, |Z t ω-Z s ω| ∂P :=
    integral_map ((hZ t).measurable.sub (hZ s).measurable).aemeasurable continuous_abs.aestronglyMeasurable
  rw [abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from hst)),← hi,h,
    integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
  simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg hm (1/α)),integral_const_mul,m]

theorem rectangle_stable_continuous_in_mean (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hl : l≤u) (hZ : ∀ t : ℝ≥0, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) (Z t)) (s : ℝ≥0) :
    Tendsto (fun t => ∫ ω, |Z t ω-Z s ω| ∂P) (𝓝 s) (𝓝 0) := by
  simp_rw [rectangle_stable_increment_first_moment l u hN ha ha2 hl hZ]
  have ha0 := zero_lt_one.trans ha
  have hc : Continuous (fun t : ℝ≥0 => (stableNormalization α*(|(t:ℝ)-s| *rectangleVolume l u))^(1/α)*(∫ x,|x| ∂(standardStableLaw α ha ha2))) := by
    exact ((((continuous_subtype_val.sub continuous_const).abs.mul continuous_const).const_mul _).rpow_const
      (fun _ => Or.inr (one_div_pos.mpr ha0).le)).mul continuous_const
  simpa only [sub_self,abs_zero,zero_mul,mul_zero,Real.zero_rpow (one_div_pos.mpr ha0).ne'] using hc.tendsto s

end SectionFour
end StablePAM
