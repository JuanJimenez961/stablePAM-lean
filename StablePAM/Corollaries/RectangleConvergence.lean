import StablePAM.Corollaries.RectangleQuantitative
import StablePAM.Corollaries.RectangleStableLaw

/-! Componentwise and finite-family mean approximation by the sharp noise for Corollary 1.3. -/
open MeasureTheory ProbabilityTheory Set Filter Function Real
open scoped Topology ENNReal
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t p : ℝ}

theorem uStar_initial_time (n : Measure (WindowAtom d)) (x : Fin d → ℝ) : uStar α β n (0,x) = 1 := by
  have h (w : ℝ → ℝ≥0∞) (m : Measure (WindowAtom d)) (c : ℝ) : sol heat w 0 (fun _ => 1) c m (0,x) = 1 := by
    have hzero (i : ℕ) (hi : i ≠ 0) : chain heat w 0 (fun _ => 1) m i (0,x) = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [chain,link,show ∀ s : ℝ, ¬(0 < s ∧ s < 0) from fun s hs => lt_asymm hs.1 hs.2]
    simp [sol,tsum_eq_single 0 hzero,chain]
  simp only [uStar,cutVer,cutoffSolTop,h,liminf_const,ENNReal.toReal_one]

theorem rectangleFullAverage_zero (l u : Fin d → ℝ) (n : Measure (WindowAtom d)) :
    rectangleFullAverage l u α β R 0 n = 0 := by simp [rectangleFullAverage,uStar_initial_time]

theorem rectangleSharpIntegral_zero (l u : Fin d → ℝ) {Z : Ω → ℝ}
    (hZ : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α R 0) Z) : Z =ᵐ[P] (fun _ => 0) := by
  apply hZ.ae_unique
  refine ⟨measurable_const,integrable_zero _ _ _,?_⟩
  have hh (q : SpaceTime d) : rectangleSharpAmplitude l u α R 0 q = 0 := by simp [rectangleSharpAmplitude]
  simp [detMarkIntegral,compInt,markAmplitude,hh]

/-- For any filter of radii and any sharp-integral versions on the same noise, the mean absolute
component error tends to zero. Positive couplings may depend arbitrarily on the radius. -/
theorem rectangle_mean_error_tendsto {ι : Type*} {L : Filter ι} (hN : SatisfiesMecke N P (intensity d α))
    (l u : Fin d → ℝ) (hl : l ≤ u) (hd : 1 ≤ d) (ha : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 ≤ t) {r c : ι → ℝ}
    (hR : Tendsto r L atTop) (hc : ∀ᶠ i in L, 0 < c i)
    (hcrit : Tendsto (fun i => (c i)^α*Real.log (r i)) L (𝓝 0)) {Z : ι → Ω → ℝ}
    (hZ : ∀ᶠ i in L, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α (r i) t) (Z i)) :
    Tendsto (fun i => ∫ ω, |rectangleFullAverage l u α (c i) (r i) t (N ω)-Z i ω| ∂P) L (𝓝 0) := by
  rcases ht.eq_or_lt with h|ht
  · subst t
    apply tendsto_const_nhds.congr'
    filter_upwards [hZ] with i hz
    rw [integral_congr_ae ((rectangleSharpIntegral_zero l u hz).mono fun ω hω => by
      change |rectangleFullAverage l u α (c i) (r i) 0 (N ω)-Z i ω| = 0
      simp only [rectangleFullAverage_zero,hω,sub_zero,abs_zero])]
    simp
  obtain ⟨C,hC,H⟩ := rectangle_quantitative_sufficiency l u hl hd ha hp hp2 hpd ht
  let A := α*sufficiencyCutoffExponent d α
  let m := fun i => (c i)^α*Real.log (r i)
  have hα := zero_lt_one.trans ha
  have hα' := one_div_pos.mpr hα
  have hbudget : ∀ᶠ i in L,A*m i ≤ 1 := by
    have h := hcrit.const_mul A
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h
  have hsmall : ∀ᶠ i in L, m i ≤ 1 := (hcrit.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h
  have he : ∀ᶠ i in L, Real.exp 1 ≤ r i := hR.eventually_ge_atTop _
  have hloc : ∀ᶠ i in L, (∫ ω, |rectangleFullAverage l u α (c i) (r i) t (N ω)-Z i ω| ∂P) ≤
        C*(m i^(1/α)+(r i)^(-1/α)) := by
    filter_upwards [hc,he,hbudget,hsmall,hZ] with i hc' hr hbud hm hz
    have hlog : 1 ≤ Real.log (r i) := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
    have hc1 : c i ≤ 1 := by
      by_contra! h
      have hpow := Real.one_lt_rpow h hα
      exact (not_lt_of_ge hm) (hpow.trans_le (le_mul_of_one_le_right (by positivity) hlog))
    exact H hN hc' hc1 hr hbud hz
  have hm : Tendsto (fun i => m i^(1/α)) L (𝓝 0) := by
    simpa only [Real.zero_rpow hα'.ne'] using hcrit.rpow_const (Or.inr hα'.le)
  have hr : Tendsto (fun i => (r i)^(-1/α)) L (𝓝 0) := by
    simpa only [neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop hα').comp hR
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) hloc
  simpa only [add_zero,mul_zero] using (hm.add hr).const_mul C

/-- The mean sum of coordinate errors tends to zero even for overlapping boxes and different terminal times. -/
theorem rectangle_family_mean_error_tendsto {J ι : Type*} [Fintype J] {L : Filter ι}
    (hN : SatisfiesMecke N P (intensity d α))
    (l u : J → Fin d → ℝ) (hl : ∀ j,l j ≤ u j) (hd : 1 ≤ d) (ha : 1 < α) (hp : α < p) (hp2 : p < 2)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) {r c : ι → ℝ}
    (hR : Tendsto r L atTop) (hc : ∀ᶠ i in L, 0 < c i)
    (hcrit : Tendsto (fun i => (c i)^α*Real.log (r i)) L (𝓝 0)) {Z : ι → Ω → J → ℝ}
    (hZ : ∀ j, ∀ᶠ i in L, IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α (r i) (t j)) (fun ω => Z i ω j)) :
    Tendsto (fun i => ∫ ω, ∑ j, |rectangleFullAverage (l j) (u j) α (c i) (r i) (t j) (N ω)-Z i ω j| ∂P) L (𝓝 0) := by
  classical
  have hdα : (d:ℝ)*(α-1)/2 < 1 := lt_of_le_of_lt (by gcongr) hpd
  have hh := tendsto_finsetSum Finset.univ (fun (j : J) _ => rectangle_mean_error_tendsto hN
    (l j) (u j) (hl j) hd ha hp hp2 hpd (ht j) hR hc hcrit (hZ j))
  rw [Finset.sum_const_zero] at hh
  apply hh.congr'
  filter_upwards [hc,Filter.eventually_all.mpr hZ] with i hci hzi
  symm
  exact integral_finsetSum (f := fun j ω => |rectangleFullAverage (l j) (u j) α (c i) (r i) (t j) (N ω)-Z i ω j|) Finset.univ (fun j _ =>
    ((integrable_rectangleFullAverage (l j) (u j) (R := r i) hN ha (hp.trans hp2) hdα hci.le (ht j)).sub (hzi j).integrable).abs)

end StablePAM.SectionFour
