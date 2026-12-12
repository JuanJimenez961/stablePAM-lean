import StablePAM.Moments.GeneralMoment
import StablePAM.Blocks.SpatialExitBarrier

/-! Comparison of all atom chains with those restricted to a spatial domain. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal Function
namespace StablePAM

def spatialAtomSet {X : Type*} (U : Set X) : Set (Atom X) := (fun p => p.2.1) ⁻¹' U

theorem measurableSet_spatialAtomSet {X : Type*} [MeasurableSpace X] {U : Set X} (hU : MeasurableSet U) :
    MeasurableSet (spatialAtomSet U) := hU.preimage (measurable_fst.comp measurable_snd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

private theorem mean_chain_succ (w : ℝ → ℝ≥0∞) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    {μ : Measure (Atom (Fin d → ℝ))} (hM : SatisfiesMecke N P μ) (hw : Measurable w) (hg : Measurable g)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) :
    (∫⁻ ω, chain heat w 0 g (N ω) (n+1) q ∂P) =
    ∫⁻ p, link heat w 0 q p*(∫⁻ ω, chain heat w 0 g (N ω) n (p.1,p.2.1) ∂P) ∂μ := by
  have hch : Measurable fun u : Atom (Fin d → ℝ) × Ω => chain heat w 0 g (N u.2) n (u.1.1,u.1.2.1) :=
    (measurable_chain_kernel heat w 0 g measurable_heat hw hg N n).comp
      (by fun_prop : Measurable fun u : Atom (Fin d → ℝ) × Ω => ((u.1.1,u.1.2.1),u.2))
  have H := ((measurable_link heat w 0 measurable_heat hw).comp
    (measurable_const.prodMk measurable_fst : Measurable fun u : Atom (Fin d → ℝ) × Ω => (q,u.1))).mul hch
  apply (hM.mecke (fun p ν => link heat w 0 q p * chain heat w 0 g ν n (p.1,p.2.1)) H _).trans
  · apply lintegral_congr; intro p
    have hp : Measurable fun ω => chain heat w 0 g (N ω) n (p.1,p.2.1) := hch.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (p,ω))
    rw [← lintegral_const_mul _ hp]
    apply lintegral_congr; intro ω
    rw [chain_add_dirac heat w 0 g (N ω) p n (p.1,p.2.1) le_rfl]
  · have he (u : Atom (Fin d → ℝ) × Ω) := chain_add_dirac heat w 0 g (N u.2) u.1 n (u.1.1,u.1.2.1) le_rfl
    simp_rw [he]; exact H

theorem chain_mono_measure {X : Type*} [MeasurableSpace X] (ρ : ℝ → X → X → ℝ≥0∞)
    (w : ℝ → ℝ≥0∞) (t₀ : ℝ) (g : ℝ × X → ℝ≥0∞) {m m' : Measure (Atom X)}
    (h : m≤m') (j : ℕ) (q : ℝ × X) : chain ρ w t₀ g m j q ≤ chain ρ w t₀ g m' j q := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    apply lintegral_mono' h
    exact fun p => mul_le_mul' le_rfl (ih _)

theorem cutoffSolTop_restrict_spatial_le (α β a : ℝ) (n : Measure (Atom (Fin d → ℝ))) (U : Set (Fin d → ℝ))
    (q : ℝ × (Fin d → ℝ)) :
    cutoffSolTop α β a (n.restrict (spatialAtomSet U)) q ≤ cutoffSolTop α β a n q := by
  exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j => chain_mono_measure _ _ _ _ Measure.restrict_le_self j q)

private theorem mean_chain_localization {α : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {U : Set (Fin d → ℝ)} (hU : MeasurableSet U)
    {g : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hg : IsHarmonic heat volume 0 g)
    (hout : ∀ s y, 0<s → y∉U → 1≤g (s,y)) (j : ℕ) (q : ℝ × (Fin d → ℝ)) :
    (∫⁻ ω, chain heat w 0 (fun _ => 1) (N ω) j q ∂P) ≤
      (∫⁻ ω, chain heat w 0 (fun _ => 1) ((N.restrict (measurableSet_spatialAtomSet hU)) ω) j q ∂P) +
      ∫⁻ ω, chain heat w 0 g (N ω) j q ∂P := by
  let A := spatialAtomSet U
  let hA : MeasurableSet A := measurableSet_spatialAtomSet hU
  let N' := N.restrict hA
  have hN' := satisfiesMecke_restrict hN hA
  induction j generalizing q with
  | zero => simp [chain]
  | succ n ih =>
    rw [mean_chain_succ _ _ hN hw measurable_const,mean_chain_succ _ _ hN' hw measurable_const,mean_chain_succ _ _ hN hw hg.measurable]
    let L := link heat w 0 q
    let X := fun p : Atom (Fin d → ℝ) => ∫⁻ ω, chain heat w 0 (fun _ => 1) (N ω) n (p.1,p.2.1) ∂P
    let Y := fun p : Atom (Fin d → ℝ) => ∫⁻ ω, chain heat w 0 (fun _ => 1) (N' ω) n (p.1,p.2.1) ∂P
    let Z := fun p : Atom (Fin d → ℝ) => ∫⁻ ω, chain heat w 0 g (N ω) n (p.1,p.2.1) ∂P
    have hmL : Measurable L := (measurable_link heat w 0 measurable_heat hw).comp (measurable_const.prodMk measurable_id)
    have hmY : Measurable Y := ((measurable_chain_kernel heat w 0 (fun _ => 1) measurable_heat hw measurable_const N' n).comp
      (by fun_prop : Measurable fun u : Atom (Fin d → ℝ) × Ω => ((u.1.1,u.1.2.1),u.2))).lintegral_prod_right'
    change (∫⁻ p, L p*X p ∂intensity d α) ≤ (∫⁻ p in A, L p*Y p ∂intensity d α) + ∫⁻ p, L p*Z p ∂intensity d α
    have hp : Measurable (A.indicator (fun p => L p*Y p)) := (hmL.mul hmY).indicator hA
    rw [← lintegral_indicator hA,← lintegral_add_left hp]
    apply lintegral_mono; intro p
    dsimp only
    by_cases h : p∈A
    · rw [indicator_of_mem h,← mul_add]
      exact mul_le_mul' le_rfl (ih (p.1,p.2.1))
    · rw [indicator_of_notMem h,zero_add]
      by_cases hs : 0<p.1
      · apply mul_le_mul' le_rfl
        dsimp only [X,Z]
        rw [lintegral_chain heat w 0 _ hN isTransitionDensity_heat hw (isHarmonic_one 0),
          lintegral_chain heat w 0 _ hN isTransitionDensity_heat hw hg]
        exact mul_le_mul' le_rfl (hout _ _ hs h)
      · simp [L,link,hs]

private theorem mean_sol_localization {α : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (c : ℝ) (hc : 0≤c)
    (hm : (∫⁻ z,w z ∂levyMeasure α)=ENNReal.ofReal c) {U : Set (Fin d → ℝ)} (hU : MeasurableSet U)
    {g : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hg : IsHarmonic heat volume 0 g)
    (hout : ∀ s y, 0<s → y∉U → 1≤g (s,y)) (q : ℝ × (Fin d → ℝ)) (hq : 0≤q.1) :
    (1:ℝ≥0∞) ≤ (∫⁻ ω, sol heat w 0 (fun _ => 1) c ((N ω).restrict (spatialAtomSet U)) q ∂P) + g q := by
  let N' := N.restrict (measurableSet_spatialAtomSet hU)
  have h (M : Kernel Ω (Atom (Fin d → ℝ))) [IsSFiniteKernel M] (f : ℝ × (Fin d → ℝ) → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ ω,sol heat w 0 f c (M ω) q ∂P) = ENNReal.ofReal (Real.exp (-(c*(q.1-0))))*
        ∑' j, ∫⁻ ω,chain heat w 0 f (M ω) j q ∂P := by
    have hmeas (j : ℕ) : Measurable fun ω => chain heat w 0 f (M ω) j q := (measurable_chain_kernel heat w 0 f measurable_heat hw hf M j).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
    simp only [sol]
    rw [lintegral_const_mul _ (Measurable.tsum hmeas),lintegral_tsum (fun j => (hmeas j).aemeasurable)]
  have H := ENNReal.tsum_le_tsum (fun j => mean_chain_localization hN hw hU hg hout j q)
  rw [ENNReal.tsum_add] at H
  have hh := mul_le_mul' (le_rfl (a := ENNReal.ofReal (Real.exp (-(c*(q.1-0)))))) H
  rw [mul_add,← h N _ measurable_const,← h N' _ measurable_const,← h N g hg.measurable,
    lintegral_sol heat w 0 _ hN isTransitionDensity_heat hw (isHarmonic_one 0) hc hm q hq,
    lintegral_sol heat w 0 _ hN isTransitionDensity_heat hw hg hc hm q hq] at hh
  exact hh

set_option maxHeartbeats 800000 in
/-- Removing all atoms outside U costs at most the Gaussian exit estimate in expected
absolute value, independently of the lower mark cutoff and the positive coupling. -/
theorem integral_abs_cutoffSolTop_restrict_spatial_le {α β a L t : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α) (hβ : 0≤β) (ha : 0<a)
    (ht : 0<t) (hL : 0≤L) {U : Set (Fin d → ℝ)} (hU : MeasurableSet U)
    {x : Fin d → ℝ} (hinside : ∀ y, (∀ i, |y i-x i|<L) → y∈U) :
    (∫ ω, |(cutoffSolTop α β a (N ω) (t,x)).toReal -
      (cutoffSolTop α β a ((N ω).restrict (spatialAtomSet U)) (t,x)).toReal| ∂P)
      ≤ 2*(d:ℝ)*Real.exp (-(L^2)/(2*t)) := by
  let G := spatialExitBarrier x (L/t) L
  let A := spatialAtomSet U
  let X := fun ω => cutoffSolTop α β a (N ω) (t,x)
  let Y := fun ω => cutoffSolTop α β a ((N ω).restrict A) (t,x)
  let B := 2*(d:ℝ)*Real.exp (-(L^2)/(2*t))
  have hB : 0≤B := by dsimp [B]; positivity
  have hG : IsHarmonic heat volume 0 G := spatialExitBarrier_harmonic .. 
  have hout (s : ℝ) (y : Fin d → ℝ) (hs : 0<s) (hy : y∉U) : 1≤G (s,y) :=
    one_le_spatialExitBarrier x y (div_nonneg hL ht.le) hs.le (fun hall => hy (hinside y hall))
  have hlow := mean_sol_localization hN (measurable_weightTop β a) (massTop α β a) (massTop_nonneg hα hβ ha)
    (lintegral_weightTop hα hβ ha) hU hG hout (t,x) ht.le
  change 1≤(∫⁻ ω,Y ω ∂P) + spatialExitBarrier x (L/t) L (t,x) at hlow
  rw [spatialExitBarrier_at_center x ht] at hlow
  have hXY (ω : Ω) : Y ω≤X ω := cutoffSolTop_restrict_spatial_le α β a (N ω) U (t,x) 
  have hX := (measurable_cutoffSolTop (d := d) (α := α) (β := β) (a := a) (N := N)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((t,x),ω))
  change Measurable X at hX
  have hY := (measurable_cutoffSolTop (α := α) (β := β) (a := a) (N := N.restrict (measurableSet_spatialAtomSet hU))).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((t,x),ω))
  change Measurable Y at hY
  have hmean : (∫⁻ ω,X ω ∂P)=1 := lintegral_cutoffSolTop hN hα hβ ha ht.le x
  have hYf := (lintegral_mono hXY).trans_eq hmean
  have hf : (∫⁻ ω,Y ω ∂P) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hYf
  have hn : ∀ᵐ ω ∂P, X ω<∞ := ae_lt_top hX (hmean ▸ ENNReal.one_ne_top)
  have hn' : ∀ᵐ ω ∂P, Y ω<∞ := hn.mono fun ω h => (hXY ω).trans_lt h
  have heq : (fun ω => |(X ω).toReal-(Y ω).toReal|) =ᵐ[P] fun ω => (X ω-Y ω).toReal := by
    filter_upwards [hn,hn'] with ω h₁ h₂
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono h₁.ne (hXY ω))),
      ENNReal.toReal_sub_of_le (hXY ω) h₁.ne]
  change (∫ ω, |(X ω).toReal-(Y ω).toReal| ∂P) ≤ B
  rw [integral_congr_ae heq,integral_toReal (f := fun ω => X ω-Y ω) (hX.sub hY).aemeasurable (hn.mono fun ω h => (tsub_le_self : X ω-Y ω≤X ω).trans_lt h),
    lintegral_sub hY hf (ae_of_all _ hXY),hmean]
  exact ENNReal.toReal_le_of_le_ofReal hB (tsub_le_iff_left.mpr hlow)

end StablePAM
