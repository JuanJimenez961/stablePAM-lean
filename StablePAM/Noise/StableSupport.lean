import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecificLimits.Basic

/-! Full support from strict stability under addition, centering, and nondegeneracy. -/
open MeasureTheory Filter Set
open scoped Topology MeasureTheory ENNReal
namespace StablePAM

private lemma dyadic_grid {K : Set ℝ} {a b r : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, r*(x+y) ∈ K) (n k : ℕ) (hk : k ≤ 2^n) :
    r^n*((2:ℝ)^n*a + k*(b-a)) ∈ K := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 ∨ k = 1 := by simp only [pow_zero] at hk; omega
    rcases h with rfl | rfl <;> simpa using ‹_›
  | succ n ih =>
    let i := min k (2^n)
    let j := k-i
    have hi : i ≤ 2^n := min_le_right _ _
    have hj : j ≤ 2^n := by dsimp [j,i]; rw [pow_succ] at hk; omega
    have hij : i+j = k := Nat.add_sub_of_le (min_le_left _ _)
    have e : (i:ℝ) + (j:ℝ) = k := by exact_mod_cast hij
    have g := hadd _ (ih i hi) _ (ih j hj)
    convert g using 1
    rw [← e,pow_succ,pow_succ]
    ring

private lemma contains_of_dyadic_grid {K : Set ℝ} (hK : IsClosed K) {a b r : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (ha0 : a < 0) (hb0 : 0 < b) (hr : 0 < r)
    (hr1 : r < 1) (h2r : 1 < 2*r) (hadd : ∀ x ∈ K, ∀ y ∈ K, r*(x+y) ∈ K) (x : ℝ) : x ∈ K := by
  rw [← hK.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have hpow := tendsto_pow_atTop_atTop_of_one_lt h2r
  have hs : Tendsto (fun n : ℕ => r^n*(b-a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).mul_const (b-a)
  obtain ⟨n,hn,hstep⟩ := ( (hpow.eventually_ge_atTop (max (x/a) (x/b))).and
    (hs.eventually_lt_const hε)).exists
  have hl : (2*r)^n*a ≤ x := by
    exact (div_le_iff_of_neg ha0).mp ((le_max_left _ _).trans hn)
  have hu : x ≤ (2*r)^n*b := by
    exact (div_le_iff₀ hb0).mp ((le_max_right _ _).trans hn)
  let step := r^n*(b-a)
  let lo := (2*r)^n*a
  have hpos : 0 < step := mul_pos (pow_pos hr _) (sub_pos.mpr (ha0.trans hb0))
  let k := ⌊(x-lo)/step⌋₊
  have hf : (k:ℝ) ≤ (x-lo)/step := Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) hpos.le)
  have hnext : (x-lo)/step < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k ≤ 2^n := by
    have h : (k:ℝ) ≤ (2:ℝ)^n := hf.trans ((div_le_iff₀ hpos).mpr (by
      dsimp [lo,step]; rw [mul_pow] at hu ⊢; nlinarith only [hu]))
    exact_mod_cast h
  let z := r^n*((2:ℝ)^n*a+k*(b-a))
  have hz : z = lo + (k:ℝ)*step := by dsimp [z,lo,step]; rw [mul_pow]; ring
  refine ⟨z,dyadic_grid ha hb hadd n k hk,?_⟩
  have H := (le_div_iff₀ hpos).mp hf
  have J := (div_lt_iff₀ hpos).mp hnext
  rw [Real.dist_eq,hz, abs_of_nonneg (by linarith : 0 ≤ x-(lo+(k:ℝ)*step))]
  change step < ε at hstep
  nlinarith only [J,hstep]

/-- An integrable, nonconstant strictly stable law has full support when the sum
normalization r satisfies 1/2 < r < 1. -/
theorem isOpenPosMeasure_of_stable_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h2r : 1 < 2*r)
    (hfixed : (μ ∗ μ).map (r * ·) = μ) (hi : Integrable (fun x : ℝ => x) μ)
    (hnd : μ ≠ Measure.dirac 0) : μ.IsOpenPosMeasure := by
  let T := fun z : ℝ × ℝ => r*(z.1 + z.2)
  have hT : Continuous T := by dsimp [T]; fun_prop
  have hmap : (μ.prod μ).map T = μ := by
    apply Eq.trans _ hfixed
    rw [Measure.conv,Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hzero : ∫ x, x ∂μ = 0 := by
    have he := integral_map (μ := μ.prod μ) hT.measurable.aemeasurable
      (f := fun x : ℝ => x) (by fun_prop)
    rw [hmap] at he
    change (∫ x, x ∂μ) = ∫ z : ℝ × ℝ, r*(z.1+z.2) ∂μ.prod μ at he
    rw [integral_const_mul,integral_add (hi.comp_fst μ) (hi.comp_snd μ),
      integral_fun_fst (fun x : ℝ => x),integral_fun_snd (fun x : ℝ => x)] at he
    simp at he
    rcases (mul_eq_zero.mp (show (2*r-1)*(∫ x, x ∂μ) = 0 by linarith only [he])) with h | h
    · linarith
    · exact h
  have hnz : ¬ (∀ᵐ x ∂μ, x = (0:ℝ)) := by
    intro hz
    apply hnd
    have he : μ.map (fun x => x) = μ.map (fun _ => (0:ℝ)) := Measure.map_congr (f := fun x : ℝ => x) (g := fun _ => (0:ℝ)) hz
    simpa using he
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hexneg : ∃ a ∈ μ.support, a < 0 := by
    by_contra! h
    have hnn : 0 ≤ᵐ[μ] (fun x : ℝ => x) := hsupp.mono fun x hx => h x hx
    exact hnz ((integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hzero)
  have hexpos : ∃ b ∈ μ.support, 0 < b := by
    by_contra! h
    have hnn : 0 ≤ᵐ[μ] (fun x : ℝ => -x) := hsupp.mono fun x hx => neg_nonneg.mpr (h x hx)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi.neg).mp (by rw [integral_neg,hzero,neg_zero])
    exact hnz (hz.mono fun x hx => by simpa using hx)
  obtain ⟨a,ha,ha0⟩ := hexneg
  obtain ⟨b,hb,hb0⟩ := hexpos
  have hadd (x : ℝ) (hx : x ∈ μ.support) (y : ℝ) (hy : y ∈ μ.support) : T (x,y) ∈ μ.support := by
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨O,hOU,hO,hm⟩ := mem_nhds_iff.mp hU
    have hpre := hT.continuousAt.preimage_mem_nhds (hO.mem_nhds hm)
    obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨A',hA',hAo,hAx⟩ := mem_nhds_iff.mp hA
    obtain ⟨B',hB',hBo,hBy⟩ := mem_nhds_iff.mp hB
    apply lt_of_lt_of_le _ (measure_mono hOU)
    rw [← hmap,Measure.map_apply hT.measurable hO.measurableSet]
    apply lt_of_lt_of_le _ (measure_mono ((Set.prod_mono hA' hB').trans hsub))
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx A' (hAo.mem_nhds hAx)).ne'
      ((Measure.mem_support_iff_forall _).mp hy B' (hBo.mem_nhds hBy)).ne'
  constructor
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  have hsupport := contains_of_dyadic_grid μ.isClosed_support ha hb ha0 hb0 hr hr1 h2r hadd x
  exact ((Measure.mem_support_iff_forall _).mp hsupport U (hU.mem_nhds hx)).ne'

end StablePAM
