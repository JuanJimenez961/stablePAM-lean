import StablePAM.Blocks.PairCutoffProbability
import StablePAM.Blocks.PairIntegratedMoment

/-! Uniform probability lower bound for the actual finite-cutoff pair coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a t p β₀ : ℝ}

/-- One K for every lower cutoff, both atoms, and every Borel observation window. -/
noncomputable def pairProbabilityK (d : ℕ) (α p β₀ t : ℝ) : ℝ :=
  (2 * Real.exp (|boundedSmallMarkRate d α p (max 1 (β₀^p))| * t))^(1/p)

theorem pairCutoffCoefficient_probability (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hb : β≤β₀) (hk : a ∈ Ioc (0:ℝ) 1)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1)
    (B : Set (Fin d → ℝ)) (e v : Atom (Fin d → ℝ)) (he : 0≤e.1) (hev : e.1≤v.1) (hv : v.1<t) :
    (2*pairProbabilityK d α p β₀ t)^(-3*p/(p-1)) ≤ P.real {ω |
      Real.exp (-(α*β₀*t/(α-1))) * (heat (v.1-e.1) v.2.1 e.2.1).toReal *
      (∫⁻ x in B, heat (t-v.1) x v.2.1).toReal / 8 ≤
      (pairCutoffCoefficient α β a t (volume.restrict B) (N ω) e v).toReal} := by
  let M := max 1 (β₀^p)
  let r := boundedSmallMarkRate d α p M
  let D := 2*Real.exp (|r| * t)
  have ht := (he.trans hev).trans hv.le
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hM : 1≤M := le_max_left _ _
  have hβM : β^p≤M := (Real.rpow_le_rpow hβ hb hp0.le).trans (le_max_right _ _)
  have hD : 1≤D := by
    have H := Real.one_le_exp (mul_nonneg (abs_nonneg r) ht)
    dsimp only [D]; linarith
  have hr {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ENNReal.ofReal (2*Real.exp (r*s)) ≤ ENNReal.ofReal D := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) hst hs (abs_nonneg _))) (by norm_num)
  apply pairCutoffCoefficient_probability_of_moments (D := D) hN ha (ha.trans hp) hβ hk _ e v he hev hv.le
    (zero_le_one.trans hD) (Real.one_le_rpow hD (one_div_pos.mpr hp0).le)
  · apply ne_top_of_le_ne_top ENNReal.one_ne_top
    apply (setLIntegral_le_lintegral _ _).trans_eq
    simpa only [heat_comm (t-v.1) _ v.2.1] using heat_lintegral_eq_one (sub_pos.mpr hv) v.2.1
  · intro i
    fin_cases i
    · have H := bounded_small_field_moment hN ha hβ hM hβM hk hp hp2 hd (e.1,e.2.1) he
      change (∫⁻ ω,cutoffSol α β a 1 (N ω) (e.1,e.2.1)^p ∂P) ≤ ENNReal.ofReal D * (1:ℝ≥0∞)^p
      simp only [ENNReal.one_rpow,mul_one]
      exact (by simpa only [heatMomentEnvelope,sub_zero,ENNReal.one_rpow,mul_one] using H :
        (∫⁻ ω,cutoffSol α β a 1 (N ω) (e.1,e.2.1)^p ∂P) ≤ ENNReal.ofReal (2*Real.exp (r*e.1))).trans (hr he (hev.trans hv.le))
    · have H := bounded_small_kernel_moment (l := e.1) hN ha hβ hM hβM hk hp hp2 hd e.2.1 (v.1,v.2.1) hev
      exact H.trans (mul_le_mul_of_nonneg_right (hr (sub_nonneg.mpr hev) (by linarith)) zero_le)
    · have H := bounded_integrated_kernel_moment hN ha hβ hM hβM hk hp hp2 hd hv v.2.1 (volume.restrict B)
      exact H.trans (mul_le_mul_of_nonneg_right (hr (sub_nonneg.mpr hv.le) (by linarith)) zero_le)
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    simp only [massTop,Real.one_rpow,mul_one]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (zero_lt_one.trans ha).le) ht
    have h' := div_le_div_of_nonneg_right h (sub_pos.mpr ha).le
    convert neg_le_neg h' using 1 <;> ring

end StablePAM
