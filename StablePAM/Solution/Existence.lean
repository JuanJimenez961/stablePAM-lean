/-
Theorem 2.4 of the manuscript, along a sequence of cut-off levels: for `1 < α < 2` with
`d (α - 1) / 2 < 1` (that is, `α < min(2, 1 + 2/d)`) and cut-off levels `a 0 ≥ a 1 ≥ … > 0`,
the cut-off solutions `u_{(a_k,∞)}(t,x)` converge almost surely and in `L¹`, and the limit is
nonnegative with mean one (`tendsto_levelSol`).

The almost sure convergence is in `Limit.lean`.  The `L¹` convergence is the uniform
integrability of `k ↦ u_{(a_k,∞)}(t,x)`, proved here in three steps.

1. The atoms with marks larger than `a k` satisfy the Mecke equation with intensity
   `dr dy 1_{z > a_k} ν_α(dz)` (`satisfiesMecke_levelKernel`, by superposition).
2. For `b ≥ a 0`, the solutions `u_{(a_k,b]}(t,x)` (`levelSolTrunc`) are bounded in `L^p` for
   some `p > 1`, uniformly in `k` (`lintegral_levelSolTrunc_rpow_le`, from `MomentBound.lean`),
   and `E|u_{(a_k,∞)}(t,x) - u_{(a_k,b]}(t,x)| ≤ 2αβ t b^{1-α} / (α-1)`
   (`lintegral_levelSol_sub_le`, Lemma 2.1).
3. A sequence that is approximated in `L¹`, uniformly in `k`, by uniformly integrable
   sequences is uniformly integrable (`unifIntegrable_of_approx`).
-/
import StablePAM.Solution.Limit
import StablePAM.Moments.MomentBound
import PoissonRM.Superposition

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

variable {d : ℕ} {α β : ℝ} {a : ℕ → ℝ}

/-! ### The atoms with marks larger than `a k` -/

/-- The Lévy measure restricted to the marks larger than `a k`. -/
noncomputable def levelMark (α : ℝ) (a : ℕ → ℝ) (k : ℕ) : Measure ℝ :=
  (levyMeasure α).restrict (Ioi (a k))

instance (α : ℝ) (a : ℕ → ℝ) (k : ℕ) : SFinite (levelMark α a k) := by
  unfold levelMark
  infer_instance

/-- The atoms with marks in the bands `0, …, k`, as a kernel on the sample space. -/
noncomputable def levelKernel (d : ℕ) (k : ℕ) : Kernel (BandSpace d) (Atom (Fin d → ℝ)) :=
  superKernel fun n => if n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0

lemma isSFiniteKernel_ite (k n : ℕ) :
    IsSFiniteKernel (if n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0) := by
  split_ifs <;> infer_instance

instance (d : ℕ) (k : ℕ) : IsSFiniteKernel (levelKernel d k) := by
  unfold levelKernel
  have := fun n => isSFiniteKernel_ite (d := d) k n
  infer_instance

lemma levelKernel_apply (k : ℕ) (ω : BandSpace d) : levelKernel d k ω = levelNoise k ω := by
  ext s hs
  rw [levelKernel, superKernel_apply, Measure.sum_apply _ hs, levelNoise,
    tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn => by
      have h : ¬ n ≤ k := by
        rw [Finset.mem_range] at hn
        omega
      simp [h]),
    Finset.sum_range]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
  simp [h]

lemma sum_bandIntensity (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) :
    Measure.sum (fun n => if n ≤ k then bandIntensity d α a n else 0)
      = (volume : Measure ℝ).prod
        ((volume : Measure (Fin d → ℝ)).prod (levelMark α a k)) := by
  have hA : Measure.sum (fun n => if n ≤ k then bandIntensity d α a n else 0)
      = ∑ n ∈ Finset.range (k + 1), bandIntensity d α a n := by
    ext s hs
    rw [Measure.sum_apply _ hs,
      tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn => by
        have h : ¬ n ≤ k := by
          rw [Finset.mem_range] at hn
          omega
        simp [h])]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp [h]
  rw [hA]
  clear hA
  induction k with
  | zero => simp [bandIntensity, band, levelMark]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold bandIntensity levelMark band
    have hdisj : Disjoint (Ioi (a k)) (Ioc (a (k + 1)) (a k)) :=
      Set.disjoint_left.mpr fun z hz hz' => (not_lt.mpr hz'.2) hz
    have hun : Ioi (a k) ∪ Ioc (a (k + 1)) (a k) = Ioi (a (k + 1)) := by
      rw [union_comm, Ioc_union_Ioi_eq_Ioi (hanti k)]
    rw [← Measure.prod_add, ← Measure.prod_add, ← Measure.restrict_union hdisj measurableSet_Ioc,
      hun]

/-- **Mecke equation for the atoms with marks larger than `a k`.** -/
theorem satisfiesMecke_levelKernel (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) :
    SatisfiesMecke (levelKernel d k) (bandMeasure d α a)
      ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levelMark α a k))) := by
  have hK : ∀ n, SatisfiesMecke (if n ≤ k then seqConfigKernel (Atom (Fin d → ℝ)) else 0)
      (bandLaw d α a n) (if n ≤ k then bandIntensity d α a n else 0) := by
    intro n
    by_cases h : n ≤ k
    · simp only [h, ↓reduceIte]
      exact satisfiesMecke_band d α a n
    · simp only [h, ↓reduceIte]
      exact ⟨fun F _ _ => by simp⟩
  have i1 := fun n => isSFiniteKernel_ite (d := d) k n
  have i2 : ∀ n, SFinite (if n ≤ k then bandIntensity d α a n else 0) := fun n => by
    split_ifs <;> infer_instance
  have h := satisfiesMecke_superKernel _ (bandLaw d α a) _ hK
  rw [sum_bandIntensity hanti k] at h
  exact h

/-! ### The solutions with jumps in `(a k, b]` -/

lemma lintegral_weightTop_levelMark (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k) (k : ℕ) :
    ∫⁻ z, weightTop β 0 z ∂(levelMark α a k) = ENNReal.ofReal (massTop α β (a k)) := by
  have e : ∀ z, (Ioi (a k)).indicator (weightTop β 0) z = weightTop β (a k) z := by
    intro z
    unfold weightTop
    by_cases hz : a k < z
    · rw [indicator_of_mem (show z ∈ Ioi (a k) from hz),
        indicator_of_mem (show z ∈ Ioi (0 : ℝ) from (ha k).trans hz),
        indicator_of_mem (show z ∈ Ioi (a k) from hz)]
    · rw [indicator_of_notMem (show z ∉ Ioi (a k) from hz),
        indicator_of_notMem (show z ∉ Ioi (a k) from hz)]
  unfold levelMark
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [e]
  exact lintegral_weightTop hα hβ (ha k)

lemma lintegral_weight_levelMark (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k) (k : ℕ) {b : ℝ}
    (hb : a k ≤ b) :
    ∫⁻ z, weight β 0 b z ∂(levelMark α a k) = ENNReal.ofReal (mass α β (a k) b) := by
  have e : ∀ z, (Ioi (a k)).indicator (weight β 0 b) z = weight β (a k) b z := by
    intro z
    unfold weight
    by_cases hz : z ∈ Ioc (a k) b
    · rw [indicator_of_mem (show z ∈ Ioi (a k) from hz.1),
        indicator_of_mem (show z ∈ Ioc 0 b from ⟨(ha k).trans hz.1, hz.2⟩),
        indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_cases hz1 : a k < z
      · rw [indicator_of_mem (show z ∈ Ioi (a k) from hz1),
          indicator_of_notMem (fun h : z ∈ Ioc 0 b => hz ⟨hz1, h.2⟩)]
      · rw [indicator_of_notMem (show z ∉ Ioi (a k) from hz1)]
  unfold levelMark
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [e]
  exact lintegral_weight hα hβ (ha k) hb

/-- The cut-off solution `u_{(a_k, b]}(t, x)`: the series (2.4) over the atoms with marks in
the bands `0, …, k`, with the weight `β z 1_{z ≤ b}`. -/
noncomputable def levelSolTrunc (α β : ℝ) (a : ℕ → ℝ) (b : ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ))
    (ω : BandSpace d) : ℝ≥0∞ :=
  sol heat (weight β 0 b) 0 (fun _ => 1) (mass α β (a k) b) (levelNoise k ω) q

lemma measurable_levelSolTrunc (α β : ℝ) (a : ℕ → ℝ) (b : ℝ) (k : ℕ) (q : ℝ × (Fin d → ℝ)) :
    Measurable (levelSolTrunc (d := d) α β a b k q) := by
  have h := (measurable_sol_kernel heat (weight β 0 b) 0 (fun _ => (1 : ℝ≥0∞)) measurable_heat
    (measurable_weight β 0 b) measurable_const (mass α β (a k) b) (levelKernel d k)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : BandSpace d => (q, ω))
  simp only [Function.comp_def, levelKernel_apply] at h
  exact h

/-- **Moment bound, uniform in the level.**  `E[u_{(a_k,b]}(t,x)^p] ≤ 2 exp(λ t)` with
`λ = cutoffRate d α β b p`, for `α < p < 2`, `d (p - 1) / 2 < 1` and `b ≥ a k`. -/
theorem lintegral_levelSolTrunc_rpow_le (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) {b : ℝ} (hb : a k ≤ b) {p : ℝ} (hp : α < p)
    (hp2 : p < 2) (hpd : (d : ℝ) * (p - 1) / 2 < 1) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∫⁻ ω, levelSolTrunc α β a b k q ω ^ p ∂(bandMeasure d α a)
      ≤ ENNReal.ofReal (2 * Real.exp (cutoffRate d α β b p * q.1)) := by
  have hα0 : 0 ≤ α := by linarith
  have hb0 : 0 ≤ b := (ha k).le.trans hb
  have hK : 0 ≤ α * β ^ p * b ^ (p - α) / (p - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hβ _)) (Real.rpow_nonneg hb0 _))
      (by linarith)
  have hκ : ∫⁻ z, weight β 0 b z ^ (1 + (p - 1)) ∂(levelMark α a k)
      ≤ ENNReal.ofReal (α * β ^ p * b ^ (p - α) / (p - α)) := by
    rw [show 1 + (p - 1) = p by ring]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_weight_rpow_le hα0 hβ le_rfl hp)
  have h := lintegral_sol_heat_rpow_le (satisfiesMecke_levelKernel (d := d) (α := α) hanti k)
    (measurable_weight β 0 b) (mass_nonneg hα hβ (ha k) hb)
    (lintegral_weight_levelMark hα hβ ha k hb) (θ := p - 1) (by linarith) (by linarith) hpd hK
    hκ q hq
  rw [show 1 + (p - 1) = p by ring] at h
  simp only [levelKernel_apply] at h
  exact h

/-- **Lemma 2.1 on the sample space of the bands.**
`E|u_{(a_k,∞)}(t,x) - u_{(a_k,b]}(t,x)| ≤ 2αβ t b^{1-α} / (α-1)` for `b ≥ a k`. -/
theorem lintegral_levelSol_sub_le (hα : 1 < α) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (k : ℕ) {b : ℝ} (hb : a k ≤ b) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    ∫⁻ ω, ((levelSol α β a k q ω - levelSolTrunc α β a b k q ω)
        + (levelSolTrunc α β a b k q ω - levelSol α β a k q ω)) ∂(bandMeasure d α a)
      ≤ ENNReal.ofReal (2 * α * β * q.1 / (α - 1) * b ^ (1 - α)) := by
  have hb0 : 0 < b := (ha k).trans_le hb
  have hle : mass α β (a k) b ≤ massTop α β (a k) := by
    have h0 := massTop_nonneg hα hβ hb0
    have h1 := mass_add_massTop α β (a k) b
    linarith
  have h := lintegral_sol_sub_le heat 0 (fun _ => (1 : ℝ≥0∞))
    (satisfiesMecke_levelKernel (d := d) (α := α) hanti k) isTransitionDensity_heat
    (measurable_weight β 0 b) (measurable_weightTop β 0) (weight_le_weightTop β 0 b)
    (isHarmonic_one 0) (mass_nonneg hα hβ (ha k) hb) hle
    (lintegral_weight_levelMark hα hβ ha k hb) (lintegral_weightTop_levelMark hα hβ ha k) q hq
    ENNReal.one_ne_top
  have e : (massTop α β (a k) - mass α β (a k) b) * (q.1 - 0) = massTop α β b * q.1 := by
    rw [← mass_add_massTop α β (a k) b]
    ring
  simp only [e, mul_one, levelKernel_apply] at h
  refine h.trans ?_
  have h1 : 1 - Real.exp (-(massTop α β b * q.1)) ≤ massTop α β b * q.1 := by
    have := Real.add_one_le_exp (-(massTop α β b * q.1))
    linarith
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * (1 - Real.exp (-(massTop α β b * q.1))) ≤ 2 * (massTop α β b * q.1) := by linarith
    _ = 2 * α * β * q.1 / (α - 1) * b ^ (1 - α) := by
        unfold massTop
        ring

/-! ### Uniform integrability -/

lemma enorm_toReal_sub_toReal_le (x y : ℝ≥0∞) :
    ‖x.toReal - y.toReal‖ₑ ≤ (x - y) + (y - x) := by
  by_cases hx : x = ∞
  · by_cases hy : y = ∞
    · simp [hx, hy]
    · rw [hx, ENNReal.top_sub hy]
      simp
  · by_cases hy : y = ∞
    · rw [hy, ENNReal.top_sub hx]
      simp
    · rw [Real.eNorm_eq_ofReal_abs, abs_toReal_sub_toReal hx hy]
      exact ENNReal.ofReal_toReal_le

/-- A sequence that is approximated in `L¹`, uniformly in the index, by uniformly integrable
sequences is uniformly integrable. -/
theorem unifIntegrable_of_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : ℕ → Ω → ℝ, UnifIntegrable g 1 μ
      ∧ ∀ k, eLpNorm (f k - g k) 1 μ ≤ ε) :
    UnifIntegrable f 1 μ := by
  rw [unifIntegrable_iff]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨δ, hδ, hgδ⟩ := unifIntegrable_iff.mp hg (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨δ, hδ, fun k s hs => ?_⟩
  have e : f k = (f k - g k) + g k := (sub_add_cancel _ _).symm
  calc eLpNorm (f k) 1 (μ.restrict s)
      = eLpNorm ((f k - g k) + g k) 1 (μ.restrict s) := by rw [← e]
    _ ≤ eLpNorm (f k - g k) 1 (μ.restrict s) + eLpNorm (g k) 1 (μ.restrict s) :=
        eLpNorm_add_le le_rfl
    _ ≤ eLpNorm (f k - g k) 1 μ + ε / 2 :=
        add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) (hgδ k s hs)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hfg k) le_rfl
    _ = ε := ENNReal.add_halves ε

/-- **Uniform integrability of the cut-off solutions**, for `1 < α < 2`, `d (α - 1) / 2 < 1`. -/
theorem uniformIntegrable_levelSolReal_of_lt (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    UniformIntegrable (levelSolReal (d := d) α β a q) 1 (bandMeasure d α a) := by
  obtain ⟨p, hp, hp2, hpd⟩ : ∃ p : ℝ, α < p ∧ p < 2 ∧ (d : ℝ) * (p - 1) / 2 < 1 := by
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 - (d : ℝ) * (α - 1) / 2 := ⟨_, rfl⟩
    have hG0 : 0 < G := by linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hm0 : 0 < min ((2 - α) / 2) (G / ((d : ℝ) + 1)) :=
      lt_min (by linarith) (by positivity)
    have h1 := min_le_left ((2 - α) / 2) (G / ((d : ℝ) + 1))
    have h2 := min_le_right ((2 - α) / 2) (G / ((d : ℝ) + 1))
    have h3 : (d : ℝ) * (G / ((d : ℝ) + 1)) ≤ G := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : (d : ℝ) * min ((2 - α) / 2) (G / ((d : ℝ) + 1)) ≤ G :=
      (mul_le_mul_of_nonneg_left h2 hd0).trans h3
    refine ⟨α + min ((2 - α) / 2) (G / ((d : ℝ) + 1)), by linarith, by linarith, ?_⟩
    linarith
  have hp1 : 1 < p := by linarith
  have ha0 : ∀ k, a k ≤ a 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hanti k).trans ih
  have hmeas : ∀ k, AEStronglyMeasurable (levelSolReal (d := d) α β a q k)
      (bandMeasure d α a) := fun k =>
    (measurable_levelSol α β a k q).ennreal_toReal.aestronglyMeasurable
  refine ⟨unifIntegrable_of_approx fun ε hε => ?_,
    iSup_eLpNorm_levelSolReal_lt_top hα hβ ha hanti q hq⟩
  obtain ⟨b, hb0, hbε⟩ : ∃ b : ℝ, a 0 ≤ b
      ∧ ENNReal.ofReal (2 * α * β * q.1 / (α - 1) * b ^ (1 - α)) ≤ ε := by
    by_cases hεt : ε = ∞
    · exact ⟨a 0, le_rfl, hεt ▸ le_top⟩
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    have ht : Tendsto (fun b : ℝ => 2 * α * β * q.1 / (α - 1) * b ^ (1 - α)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := α - 1) (by linarith)).const_mul
        (2 * α * β * q.1 / (α - 1))
      simp only [neg_sub, mul_zero] at h
      exact h
    obtain ⟨b, hb1, hb2⟩ :=
      ((ht.eventually (gt_mem_nhds he)).and (eventually_ge_atTop (a 0))).exists
    exact ⟨b, hb2, ENNReal.ofReal_le_of_le_toReal hb1.le⟩
  have hmeasT : ∀ k, AEStronglyMeasurable
      (fun ω : BandSpace d => (levelSolTrunc α β a b k q ω).toReal) (bandMeasure d α a) :=
    fun k => (measurable_levelSolTrunc α β a b k q).ennreal_toReal.aestronglyMeasurable
  refine ⟨fun k ω => (levelSolTrunc α β a b k q ω).toReal, ?_, fun k => ?_⟩
  · exact (uniformIntegrable_toReal_of_lintegral_rpow_le
      (fun k => measurable_levelSolTrunc α β a b k q) hp1 ENNReal.ofReal_ne_top
      (fun k => lintegral_levelSolTrunc_rpow_le hα hβ ha hanti k ((ha0 k).trans hb0) hp hp2 hpd
        q hq)).unifIntegrable
  · rw [eLpNorm_one_eq_lintegral_eNorm ((hmeas k).sub (hmeasT k))]
    refine (lintegral_mono fun ω => ?_).trans
      ((lintegral_levelSol_sub_le hα hβ ha hanti k ((ha0 k).trans hb0) q hq).trans hbε)
    exact enorm_toReal_sub_toReal_le _ _

/-! ### Theorem 2.4 along a sequence of cut-off levels -/

/-- **Theorem 2.4 (convergence of the cut-off solutions), along a sequence of cut-off levels.**
Let `1 < α < 2`, `d (α - 1) / 2 < 1`, `β ≥ 0`, `t ≥ 0`, and let `a 0 ≥ a 1 ≥ … > 0` be cut-off
levels.  Then `u_{(a_k,∞)}(t,x)` converges almost surely and in `L¹` to `limitSol`, which is
nonnegative and has mean one. -/
theorem tendsto_levelSol (hα : 1 < α) (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1)
    (hβ : 0 ≤ β) (ha : ∀ k, 0 < a k) (hanti : ∀ k, a (k + 1) ≤ a k) (q : ℝ × (Fin d → ℝ))
    (hq : 0 ≤ q.1) :
    (∀ᵐ ω ∂(bandMeasure d α a),
        Tendsto (fun k => levelSolReal α β a q k ω) atTop (𝓝 (limitSol α β a q ω)))
      ∧ Tendsto (fun k => eLpNorm (levelSolReal α β a q k - limitSol α β a q) 1
          (bandMeasure d α a)) atTop (𝓝 0)
      ∧ (∀ᵐ ω ∂(bandMeasure d α a), 0 ≤ limitSol α β a q ω)
      ∧ ∫ ω, limitSol α β a q ω ∂(bandMeasure d α a) = 1 :=
  have hUI := uniformIntegrable_levelSolReal_of_lt hα hα2 hαd hβ ha hanti q hq
  ⟨ae_tendsto_limitSol hα hβ ha hanti q hq, tendsto_eLpNorm_limitSol hα hβ ha hanti q hq hUI,
    limitSol_nonneg hα hβ ha hanti q hq, integral_limitSol hα hβ ha hanti q hq hUI⟩

end StablePAM

#print axioms StablePAM.satisfiesMecke_levelKernel
#print axioms StablePAM.lintegral_levelSolTrunc_rpow_le
#print axioms StablePAM.uniformIntegrable_levelSolReal_of_lt
#print axioms StablePAM.tendsto_levelSol
