import StablePAM.Blocks.SpatialRestrictedChains
import StablePAM.Solution.MildEq

/-! Quantitative locality of the full stable PAM on coupled noises that agree in a spatial region. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal Function
open scoped Topology
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N M : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] [IsSFiniteKernel M] {α β L t : ℝ}

theorem cutoffSolTop_real_L1_tendsto_uStar (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) (x : Fin d → ℝ) :
    Tendsto (fun a => ∫ ω, |uStar α β (N ω) (t,x)-(cutoffSolTop α β a (N ω) (t,x)).toReal| ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hz := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lintegral_Dfun hN hα hα2 hd hβ t x ht)
  rw [ENNReal.toReal_zero] at hz
  apply hz.congr; intro a; symm
  have h₁ : Measurable (fun ω => uStar α β (N ω) (t,x)) := (measurable_uStar _ _).comp (measurable_const.prodMk N.measurable)
  have h₂ := (measurable_cutoffSolTop (d := d) (α := α) (β := β) (a := a) (N := N)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((t,x),ω))
  change Measurable (fun ω => cutoffSolTop α β a (N ω) (t,x)) at h₂
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => abs_nonneg (uStar α β (N ω) (t,x)-(cutoffSolTop α β a (N ω) (t,x)).toReal)))
    (continuous_abs.measurable.comp (h₁.sub h₂.ennreal_toReal)).aestronglyMeasurable]
  apply congrArg ENNReal.toReal; apply lintegral_congr_ae
  filter_upwards [ae_cutVer_eq (β := β) hN] with ω hω
  simp only [Dfun,hω,Real.eNorm_eq_ofReal_abs]

private theorem integral_abs_triangle {A B C : Ω → ℝ} (ha : Integrable A P) (hb : Integrable B P)
    (hc : Integrable C P) :
    (∫ ω, |A ω-C ω| ∂P) ≤ (∫ ω, |A ω-B ω| ∂P) + ∫ ω, |B ω-C ω| ∂P := by
  rw [← integral_add (f := fun ω => |A ω-B ω|) (g := fun ω => |B ω-C ω|) (ha.sub hb).abs (hb.sub hc).abs]
  exact integral_mono (ha.sub hc).abs ((ha.sub hb).abs.add (hb.sub hc).abs) (fun ω => abs_sub_le _ _ _)

/-- Two full solutions whose noises coincide in U have exponentially small expected difference
at points a positive distance from the exterior. The noises can be coupled arbitrarily outside U. -/
theorem integral_abs_uStar_resampling_le (hN : SatisfiesMecke N P (intensity d α)) (hM : SatisfiesMecke M P (intensity d α))
    (hα : 1<α) (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0<t) (hL : 0≤L)
    {U : Set (Fin d → ℝ)} (hU : MeasurableSet U) {x : Fin d → ℝ} (hin : ∀ y, (∀ i, |y i-x i|<L) → y∈U)
    (hagree : ∀ᵐ ω ∂P, (N ω).restrict (spatialAtomSet U)=(M ω).restrict (spatialAtomSet U)) :
    (∫ ω, |uStar α β (N ω) (t,x)-uStar α β (M ω) (t,x)| ∂P) ≤ 4*(d:ℝ)*Real.exp (-(L^2)/(2*t)) := by
  let A := fun ω => uStar α β (N ω) (t,x)
  let B := fun ω => uStar α β (M ω) (t,x)
  let f := fun a ω => (cutoffSolTop α β a (N ω) (t,x)).toReal
  let g := fun a ω => (cutoffSolTop α β a (M ω) (t,x)).toReal
  let E := 2*(d:ℝ)*Real.exp (-(L^2)/(2*t))
  have h₁ : Integrable A P := ((tendsto_cutoffSolTop hN hα hα2 hd hβ (t,x) ht.le).2.1).congr (Filter.EventuallyEq.symm (ae_uStar_eq (q := (t,x)) hN hα hβ ht.le))
  have h₂ : Integrable B P := ((tendsto_cutoffSolTop hM hα hα2 hd hβ (t,x) ht.le).2.1).congr (Filter.EventuallyEq.symm (ae_uStar_eq (q := (t,x)) hM hα hβ ht.le))
  have hi {a : ℝ} (ha : 0<a) {J : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel J] (hJ : SatisfiesMecke J P (intensity d α)) :
      Integrable (fun ω => (cutoffSolTop α β a (J ω) (t,x)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top ((measurable_cutoffSolTop (N := J)).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((t,x),ω))).aemeasurable
      (by rw [lintegral_cutoffSolTop hJ hα hβ ha ht.le x]; simp)
  have hlocal (a : ℝ) (ha : 0<a) : (∫ ω, |f a ω-g a ω| ∂P) ≤ E+E := by
    let Y := fun ω => (cutoffSolTop α β a ((N ω).restrict (spatialAtomSet U)) (t,x)).toReal
    have hm := (measurable_cutoffSolTop (d := d) (α := α) (β := β) (a := a) (N := N.restrict (measurableSet_spatialAtomSet hU))).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((t,x),ω))
    change Measurable (fun ω => cutoffSolTop α β a ((N ω).restrict (spatialAtomSet U)) (t,x)) at hm
    have hy : Integrable Y P := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono (fun ω => cutoffSolTop_restrict_spatial_le α β a (N ω) U (t,x))).trans_eq
        (lintegral_cutoffSolTop hN hα hβ ha ht.le x)))
    have hx := integral_abs_cutoffSolTop_restrict_spatial_le hN hα hβ ha ht hL hU hin
    have hz := integral_abs_cutoffSolTop_restrict_spatial_le hM hα hβ ha ht hL hU hin
    apply (integral_abs_triangle (hi ha hN) hy (hi ha hM)).trans (add_le_add hx _)
    apply le_trans (le_of_eq (integral_congr_ae ?_)) hz
    filter_upwards [hagree] with ω h
    dsimp only [Y,g]; rw [h,abs_sub_comm]
  have h₃ := cutoffSolTop_real_L1_tendsto_uStar hN hα hα2 hd hβ ht.le x
  have h₄ := cutoffSolTop_real_L1_tendsto_uStar hM hα hα2 hd hβ ht.le x
  have H := (h₃.add_const (E+E)).add h₄
  rw [zero_add,add_zero] at H
  have key : (∫ ω,|A ω-B ω| ∂P) ≤ E+E := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds H
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h1 := integral_abs_triangle h₁ (hi ha hN) h₂
    have h2 := integral_abs_triangle (hi ha hN) (hi ha hM) h₂
    have h3 := hlocal a ha
    change (∫ ω,|A ω-B ω| ∂P) ≤ (∫ ω,|A ω-f a ω| ∂P)+(E+E)+∫ ω,|B ω-g a ω| ∂P
    change (∫ ω,|A ω-B ω| ∂P) ≤ (∫ ω,|A ω-f a ω| ∂P)+(∫ ω,|f a ω-B ω| ∂P) at h1
    change (∫ ω,|f a ω-B ω| ∂P) ≤ (∫ ω,|f a ω-g a ω| ∂P)+(∫ ω,|g a ω-B ω| ∂P) at h2
    simp_rw [abs_sub_comm (g a _) (B _)] at h2
    linarith
  exact key.trans_eq (by dsimp [E]; ring)

end StablePAM
