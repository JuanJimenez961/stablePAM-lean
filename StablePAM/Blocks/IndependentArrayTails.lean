import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Independent null arrays whose aggregate right tails diverge cannot have weakly
convergent row sums. Symmetrization and integration over a frequency interval avoid
any cancellation peculiar to a single frequency. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ComplexConjugate

namespace StablePAM

private noncomputable def differenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun p : ℝ × ℝ => p.1 - p.2)

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (differenceLaw μ) :=
  by unfold differenceLaw; infer_instance

private lemma differenceLaw_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    charFun (differenceLaw μ) u = ((‖charFun μ u‖ ^ 2 : ℝ) : ℂ) := by
  have hind : (fun p : ℝ × ℝ => p.1) ⟂ᵢ[μ.prod μ] (fun p => -p.2) :=
    indepFun_prod (X := id) (Y := Neg.neg) measurable_id measurable_neg
  have he := congrFun (hind.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)) u
  have hmap : (μ.prod μ).map (fun p : ℝ × ℝ => -p.2) = μ.map (fun x => (-1:ℝ)*x) := by
    rw [show (fun p : ℝ × ℝ => -p.2) = (fun x : ℝ => (-1:ℝ)*x) ∘ Prod.snd by ext; simp, ← Measure.map_map (by fun_prop) measurable_snd, measurePreserving_snd.map_eq]
  change charFun _ u = charFun ((μ.prod μ).map Prod.fst) u * charFun ((μ.prod μ).map (fun p : ℝ × ℝ => -p.2)) u at he
  rw [hmap, charFun_map_mul, neg_one_mul, charFun_neg, measurePreserving_fst.map_eq, Complex.mul_conj'] at he
  simpa only [differenceLaw,sub_eq_add_neg,Complex.ofReal_pow] using he

/-- If one independent copy stays within `r` with probability at least one half,
a right tail beyond `2*r` is controlled by the absolute tail of the difference. -/
private theorem tail_le_two_difference (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hc : 1/2 ≤ μ.real {x | |x| ≤ r}) :
    μ.real (Ioi (2*r)) ≤ 2 * (differenceLaw μ).real {x | r < |x|} := by
  have h := measureReal_mono (μ := μ.prod μ) (s₁ := Ioi (2*r) ×ˢ {x | |x| ≤ r})
    (s₂ := (fun p : ℝ × ℝ => p.1-p.2) ⁻¹' {x | r < |x|}) (by
      intro p hp
      obtain ⟨h₁,h₂⟩ := hp
      change 2*r < p.1 at h₁
      change |p.2| ≤ r at h₂
      change r < |p.1 - p.2|
      linarith [le_abs_self (p.1-p.2),le_abs_self p.2])
  rw [measureReal_prod_prod] at h
  rw [differenceLaw, map_measureReal_apply (by fun_prop) (measurableSet_lt measurable_const continuous_abs.measurable)]
  nlinarith [mul_nonneg (measureReal_nonneg (μ := μ) (s := Ioi (2*r))) (sub_nonneg.mpr hc)]

private theorem sum_deficit_bound {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hp : 1/4 ≤ ∏ i ∈ s, a i) :
    ∑ i ∈ s, (1 - a i) ≤ Real.log 4 := by
  have hle : ∏ i ∈ s, a i ≤ ∏ i ∈ s, Real.exp (a i-1) :=
    Finset.prod_le_prod₀ ha fun i _ => by linarith [Real.add_one_le_exp (a i - 1)]
  rw [← Real.exp_sum] at hle
  have hlog := Real.log_le_log (by norm_num : 0 < (1/4:ℝ)) (hp.trans hle)
  rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog
  rw [show (∑ i ∈ s, (1-a i)) = -(∑ i ∈ s, (a i-1)) by rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intros; ring]
  linarith

/-- A finite-row estimate. A lower bound on the row characteristic function in an
interval around zero controls the entire sum of large right-tail probabilities. -/
theorem independent_row_tail_sum_le {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {r : ℝ} (hr : 0 < r)
    (hcenter : ∀ i ∈ s, 1/2 ≤ (μ i).real {x | |x| ≤ r})
    (hprod : ∀ u, |u| ≤ 2*r⁻¹ → 1/2 ≤ ‖∏ i ∈ s, charFun (μ i) u‖) :
    ∑ i ∈ s, (μ i).real (Ioi (2*r)) ≤ 4 * Real.log 4 := by
  let b := 2*r⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let D (i : ι) (u : ℝ) := 1 - ‖charFun (μ i) u‖^2
  have hn (i : ι) (u : ℝ) : 0 ≤ D i u := by
    dsimp [D]; nlinarith [norm_nonneg (charFun (μ i) u),norm_charFun_le_one (μ := μ i) u, sq_nonneg (1-‖charFun (μ i) u‖), mul_self_le_mul_self (norm_nonneg _) (norm_charFun_le_one (μ := μ i) u)]
  have hcont (i : ι) : Continuous (D i) := by dsimp [D]; fun_prop
  have htail (i : ι) (hi : i ∈ s) : (μ i).real (Ioi (2*r)) ≤ r * ∫ u in -b..b, D i u := by
    have H := measureReal_abs_gt_le_integral_charFun (μ := differenceLaw (μ i)) hr
    simp_rw [differenceLaw_charFun, ← Complex.ofReal_one, ← Complex.ofReal_sub] at H
    rw [show -2*r⁻¹ = -b by dsimp [b]; ring, intervalIntegral.integral_ofReal, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith : -b ≤ b) (fun x _ => hn i x))] at H
    exact (tail_le_two_difference (μ i) r (hcenter i hi)).trans (by dsimp [D]; linarith)
  calc
    _ ≤ ∑ i ∈ s, r * ∫ u in -b..b, D i u := Finset.sum_le_sum htail
    _ = r * ∫ u in -b..b, ∑ i ∈ s, D i u := by rw [intervalIntegral.integral_finsetSum (fun i (_ : i ∈ s) => (hcont i).intervalIntegrable _ _), Finset.mul_sum]
    _ ≤ r * ∫ _u in -b..b, Real.log 4 := by
      gcongr
      apply intervalIntegral.integral_mono_on (by linarith) ((continuous_finsetSum _ fun i _ => hcont i).intervalIntegrable _ _) (by simp)
      intro u hu
      apply sum_deficit_bound _ _ (fun _ _ => sq_nonneg _)
      have h := hprod u (abs_le.mpr hu)
      rw [norm_prod] at h
      rw [Finset.prod_pow]
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) h]
    _ = _ := by simp [b, intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring

/-- Tight probability laws have characteristic functions uniformly bounded away from
zero on some common neighborhood of the origin. -/
theorem charFun_norm_lower_of_tight {ι : Type*} {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (ht : IsTightMeasureSet (range ν)) :
    ∃ δ > 0, ∀ i u, |u| ≤ δ → 1/2 ≤ ‖charFun (ν i) u‖ := by
  classical
  obtain ⟨K,hK,hsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht (ENNReal.ofReal (1/8)) (by norm_num)
  obtain ⟨M,hM,hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨(4*M)⁻¹, by positivity, ?_⟩
  intro i u hu
  let F (x : ℝ) := Complex.exp (Complex.I * ((u*x : ℝ) : ℂ))
  have hnorm (x : ℝ) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hI : Integrable F (ν i) := (integrable_const (1:ℝ)).mono' (by dsimp [F]; fun_prop) (ae_of_all _ fun x => (hnorm x).le)
  have hcf : charFun (ν i) u = ∫ x, F x ∂(ν i) := by simp [F,charFun_apply_real,mul_comm Complex.I]
  have hind := (integrable_const (μ := ν i) (2:ℝ)).indicator hK.isClosed.measurableSet.compl
  have h := norm_integral_le_of_norm_le (μ := ν i) (f := fun x => F x-1)
    ((integrable_const (1/4:ℝ)).add hind) (ae_of_all _ fun x => by
      change ‖F x-1‖ ≤ 1/4 + Kᶜ.indicator (fun _ => (2:ℝ)) x
      by_cases hx : x ∈ K
      · rw [indicator_of_notMem (by simpa using hx : x ∉ Kᶜ),add_zero]
        calc
          _ ≤ |u*x| := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = |u| * |x| := abs_mul _ _
          _ ≤ (4*M)⁻¹ * M := mul_le_mul hu (hbound x hx) (abs_nonneg x) (by positivity)
          _ = 1/4 := by field_simp
      · rw [indicator_of_mem (by simpa using hx : x ∈ Kᶜ)]
        linarith [norm_sub_le (F x) (1:ℂ),hnorm x,norm_one (α := ℂ)])
  have hm : (ν i).real Kᶜ ≤ 1/8 := (ENNReal.toReal_mono (by simp) (hsmall (ν i) ⟨i,rfl⟩)).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul, ← hcf] at h
  simp only [Pi.add_apply,integral_add (integrable_const _) hind,integral_const,probReal_univ,integral_indicator hK.isClosed.measurableSet.compl,smul_eq_mul,measureReal_restrict_apply_univ] at h
  have hl := norm_sub_norm_le (1:ℂ) (charFun (ν i) u)
  rw [norm_one,norm_sub_rev] at hl
  linarith

/-- Section 5.1, the null-array obstruction. If the independent array is infinitesimal
and its aggregate right tails diverge at every threshold, its row sums cannot converge
in distribution to any real law. The index sets and probability spaces may vary by row. -/
theorem not_tendstoInDistribution_of_independent_tail_divergence
    {ι Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] (s : ∀ n, Finset (ι n)) (W : ∀ n, ι n → Ω n → ℝ)
    (hm : ∀ n i, Measurable (W n i)) (hind : ∀ n, iIndepFun ((s n).restrict (W n)) (P n))
    (hnull : ∀ r > 0, ∀ᶠ n in atTop, ∀ i ∈ s n, (P n).real {ω | r < |W n i ω|} ≤ 1/2)
    (hdiv : ∀ z > 0, Tendsto (fun n => ∑ i ∈ s n, (P n).real {ω | z < W n i ω}) atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → ℝ) :
    ¬ TendstoInDistribution (fun n ω => ∑ i ∈ s n, W n i ω) atTop Z P P' := by
  intro hconv
  let ν (n : ℕ) := (P n).map (fun ω => ∑ i ∈ s n, W n i ω)
  have ht : IsTightMeasureSet (range ν) := isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hconv.tendsto_charFun
  obtain ⟨δ,hδ,hd⟩ := charFun_norm_lower_of_tight ht
  let r := 2/δ
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨n,hn,hg⟩ := ((hnull r hr).and ((hdiv (2*r) (by positivity)).eventually_gt_atTop (4*Real.log 4))).exists
  let μ (i : ι n) := (P n).map (W n i)
  have hcen (i : ι n) (hi : i ∈ s n) : 1/2 ≤ (μ i).real {x | |x| ≤ r} := by
    rw [show {x : ℝ | |x| ≤ r} = {x | r < |x|}ᶜ by ext; simp,measureReal_compl (measurableSet_lt measurable_const continuous_abs.measurable),probReal_univ]
    dsimp [μ]; rw [map_measureReal_apply (hm _ _) (measurableSet_lt measurable_const continuous_abs.measurable)]
    change 1/2 ≤ 1 - (P n).real {ω | r < |W n i ω|}
    linarith [hn i hi]
  have hprod (u : ℝ) (hu : |u| ≤ 2*r⁻¹) : 1/2 ≤ ‖∏ i ∈ s n, charFun (μ i) u‖ := by
    have h := congrFun ((hind n).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hm n i).aemeasurable)) u
    apply (hd n u (hu.trans_eq (by dsimp [r]; field_simp))).trans_eq
    exact congrArg norm (h.trans (Finset.prod_apply _ _ _))
  have h := independent_row_tail_sum_le (s n) μ hr hcen hprod
  simpa [μ, map_measureReal_apply (hm _ _) measurableSet_Ioi, preimage,mem_Ioi] using (not_lt_of_ge h)
    (by simpa [μ,map_measureReal_apply (hm _ _) measurableSet_Ioi,preimage,mem_Ioi] using hg)

end StablePAM
