import StablePAM

/-! Witnesses for the manuscript correspondence audit. Run with
`lake env lean scripts/AdversarialChecks.lean`. -/
open MeasureTheory ProbabilityTheory ENNReal Set Filter
open scoped Topology NNReal
namespace Audit
open StablePAM StablePAM.SectionFour

/-- Absolute first mark mass diverges without the lower cutoff. -/
theorem full_mark_mass_infinite {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ∫⁻ z, weightTop β 0 z ∂levyMeasure α = ∞ := by
  by_contra hf
  let M := ∫⁻ z, weightTop β 0 z ∂levyMeasure α
  have hfin : M ≠ ∞ := hf
  have hpos : 0 < α*β/(α-1) := by positivity
  have ht : Tendsto (fun a : ℝ => massTop α β a) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα)).const_mul_atTop hpos
  have leM (a : ℝ) (ha : 0 < a) : massTop α β a ≤ M.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M.toReal)).mp
    rw [ENNReal.ofReal_toReal hfin,← lintegral_weightTop hα hβ.le ha]
    apply lintegral_mono
    exact indicator_le_indicator_of_subset (Ioi_subset_Ioi ha.le) (fun _ => zero_le)
  have he := (ht.eventually_gt_atTop M.toReal).and self_mem_nhdsWithin
  obtain ⟨a,ha,ha0⟩ := he.exists
  exact (not_lt_of_ge (leM a ha0)) ha

/-- The uncompensated intensity part at zero cutoff is not Bochner integrable. -/
theorem full_mark_not_integrable {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ¬ Integrable (fun z => (weightTop β 0 z).toReal) (levyMeasure α) := by
  intro h
  have hlt := h.hasFiniteIntegral
  change (∫⁻ z, ‖(weightTop β 0 z).toReal‖ₑ ∂levyMeasure α) < ∞ at hlt
  have hval (z : ℝ) : ‖(weightTop β 0 z).toReal‖ₑ = weightTop β 0 z := by
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    by_cases hz : z ∈ Ioi (0:ℝ) <;> simp [weightTop,hz]
  simp only [hval,full_mark_mass_infinite hα hβ,lt_self_iff_false] at hlt

theorem totalized_full_mark_integral {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    (∫ z, (weightTop β 0 z).toReal ∂levyMeasure α) = 0 :=
  integral_undef (full_mark_not_integrable hα hβ)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α β : ℝ}
/-- The fixed predictable representative and the full functional agree outside
a common null set, including at the random integration points. -/
theorem simultaneous_representation (hN : SatisfiesMecke N P (intensity d α)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (x : Fin d → ℝ),
      predictableSolution α β N (t,ω) x = uStar α β (N ω) (t,x) := by
  exact ae_predictableSolution_eq_uStar hN

/-- Instantiate Proposition 2.6 on constructed noise, with genuinely nonempty small and large bands. -/
theorem critical_nonempty_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      eLpNorm (fun ω => (cutoffSol (3/2) 1 (1/2) (3/2) (N ω) (1,0)).toReal - 1) (ENNReal.ofReal (3/2)) P < ∞ := by
  obtain ⟨Ω, m, P, N, hP, hsf, hN⟩ := exists_poisson 1 (3/2)
  let _ := hP
  let _ := hsf
  refine ⟨Ω,m,P,N,hP,hN,?_⟩
  have hcrit : (3/2:ℝ)*1^(3/2:ℝ)*Real.log (3/2:ℝ) ≤ 1 := by
    rw [Real.one_rpow,mul_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]
  exact lt_of_le_of_lt (critical_field_centered_explicit (p := 7/4) hN (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 zero_le_one zero_lt_one le_rfl (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (by norm_num) hcrit (1,0) (by norm_num) (by norm_num)) ENNReal.ofReal_lt_top
/-- In d=2 the event uses the sup norm, while the usual Gaussian uses the Euclidean norm. -/
theorem truncation_norm_example :
    ((1, (1 : Fin 2 → ℝ), (11 : ℝ)/5) : Atom (Fin 2 → ℝ)) ∈ truncSet 2 0 1 1 ∧
      ¬(1 + Real.sqrt 2 < (11:ℝ)/5) := by
  constructor
  · change (1:ℝ) ∈ Ioo 0 2 ∧ 1 * (1 + ‖(1 : Fin 2 → ℝ) - 0‖) ^ (1:ℝ) < 11/5
    norm_num [mem_Ioo]
  · have h := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    have hp := Real.sqrt_nonneg (2:ℝ)
    nlinarith

namespace Insertion
def future : Set (Atom Unit) := Prod.fst ⁻¹' Ioi 1
private lemma future_meas : MeasurableSet future := (measurableSet_Ioi (a := (1:ℝ))).preimage (measurable_fst : Measurable (Prod.fst : Atom Unit → ℝ))
noncomputable def F (_ : Atom Unit) (m : Measure (Atom Unit)) : ℝ := if m future = ∞ then 1 else 0
theorem invariant : IsPredictableFun F := by
  intro p x m _
  have hd : Measure.dirac x future ≠ ∞ := measure_ne_top _ _
  simp only [F,add_apply,ENNReal.add_eq_top,hd,or_false]
noncomputable def futureAtoms : Measure (Atom Unit) := Measure.sum (fun n : ℕ => Measure.dirac ((n:ℝ)+2,(),1))
lemma future_mass : futureAtoms future = ∞ := by
  rw [futureAtoms,Measure.sum_apply _ future_meas]
  have h (n : ℕ) : ((n:ℝ)+2,(),1) ∈ future := by change 1 < (n:ℝ)+2; linarith [Nat.cast_nonneg (α := ℝ) n]
  simp [Measure.dirac_apply' _ future_meas,h]
lemma no_past : strictPast 1 futureAtoms = 0 := by
  unfold strictPast
  apply Measure.restrict_eq_zero.mpr
  have hm' : MeasurableSet {z : Atom Unit | 0 < z.1 ∧ z.1 < (1:ℝ)} := measurableSet_Ioo.preimage measurable_fst
  change futureAtoms {z : Atom Unit | 0 < z.1 ∧ z.1 < (1:ℝ)} = 0
  rw [futureAtoms,Measure.sum_apply _ hm']
  have h (n : ℕ) : ((n:ℝ)+2,(),1) ∉ {z : Atom Unit | 0 < z.1 ∧ z.1 < (1:ℝ)} := by
    change ¬ (0 < (n:ℝ)+2 ∧ (n:ℝ)+2 < 1); intro h; linarith [Nat.cast_nonneg (α := ℝ) n]
  simp [Measure.dirac_apply' _ hm', h]
theorem strict_past_not_enough :
    IsPredictableFun F ∧ strictPast 1 futureAtoms = strictPast 1 0 ∧
      F (1,(),1) futureAtoms ≠ F (1,(),1) 0 := by
  exact ⟨invariant,by simpa [strictPast] using no_past,by simp [F,future_mass]⟩
end Insertion

namespace Observation
abbrev A := StablePAM.Atom (Fin 1 → ℝ)
def negativeTimeAtom : A := (-1,0,1)
theorem previous_time_atom :
    (Measure.dirac negativeTimeAtom).restrict {z : A | z.1 ≤ (0 : ℝ)} ≠ 0 ∧
    (Measure.dirac negativeTimeAtom).restrict {z : A | 0 < z.1 ∧ z.1 ≤ (0 : ℝ)} = 0 := by
  classical
  have hNonpos : MeasurableSet {z : A | z.1 ≤ (0:ℝ)} :=
    (measurableSet_Iic (a := (0:ℝ))).preimage (measurable_fst : Measurable (Prod.fst : A → ℝ))
  have hMem : negativeTimeAtom ∈ {z : A | z.1 ≤ (0:ℝ)} := by norm_num [negativeTimeAtom]
  constructor
  · rw [restrict_dirac' (a := negativeTimeAtom) hNonpos, ite_eq_left hMem]
    exact Measure.dirac_ne_zero
  · have he : {z : A | 0 < z.1 ∧ z.1 ≤ (0:ℝ)} = ∅ := by ext z; simp
    rw [he,Measure.restrict_empty]
end Observation

namespace SplitControl
private abbrev ρ : ℝ → Unit → Unit → ℝ≥0∞ := fun _ _ _ => 1
private abbrev w : ℝ → ℝ≥0∞ := fun _ => 1
private abbrev g : ℝ × Unit → ℝ≥0∞ := fun _ => 1
private noncomputable abbrev n := Measure.dirac ((1, (), 1) : StablePAM.Atom Unit)

private lemma value (l t : ℝ) :
    StablePAM.solK ρ w 0 n (l,()) (t,()) =
      1 + (if l < 1 ∧ 1 < t then 1 else 0) := by
  unfold StablePAM.solK StablePAM.sol
  change ENNReal.ofReal (Real.exp (-(0 * (t-l)))) * (∑' j, StablePAM.chain ρ w l g n j (t,())) = _
  simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' (f := fun k => StablePAM.chain ρ w l g n (k+1) (t,())) CompleteLattice.summable]
  simp [StablePAM.chain, StablePAM.link]

/-- A split at the time of the single atom drops its contribution. -/
theorem fails_at_atom :
    StablePAM.solK ρ w 0 n (0,()) (2,()) ≠
      ∫⁻ y, StablePAM.solK ρ w 0 n (0,()) (1,y) *
        StablePAM.solK ρ w 0 n (1,y) (2,()) ∂Measure.dirac () := by
  rw [lintegral_dirac]
  norm_num [value]
end SplitControl

/-- The right-hand side of (4.22) vanishes at x=0 for a law supported at +1.
This tests the full-support hypothesis used to obtain uniform positivity. -/
theorem generator_support_control :
    ¬ ∃ c : ℝ, 0 < c ∧ c ≤ 2 / ((3/2 : ℝ) - 1) *
      ∫ y, (if 0 + 1*y < 0 then (-(0 + 1*y))^(1-(3/2 : ℝ)) else 0) ∂Measure.dirac (1:ℝ) := by
  norm_num

/-- A concrete instance of (4.23) at the proven radius, midpoint time, and spatial argument zero. -/
theorem standard_stable_clock_nonempty :
    0 < oneSidedGenerator (3/2) (smoothedAbs
      (standardStableLaw (3/2) (by norm_num) (by norm_num))
      (windowClockScale 1 (3/2) (stableNormalization (3/2))
        (windowClockRadius 1 (3/2) 2) 2 1)) 0 := by
  obtain ⟨k,hk,h⟩ := standardStable_generator_uniform_positive (d := 1) (α := 3/2) (K := 1)
    (t := 2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hk.trans_le (h _ le_rfl 1 (by constructor <;> norm_num) 0 (by norm_num))

end Audit

#print axioms Audit.full_mark_mass_infinite
#print axioms Audit.full_mark_not_integrable
#print axioms Audit.totalized_full_mark_integral
#print axioms Audit.simultaneous_representation
#print axioms Audit.critical_nonempty_instance
#print axioms Audit.truncation_norm_example
#print axioms Audit.Insertion.strict_past_not_enough
#print axioms Audit.Observation.previous_time_atom
#print axioms Audit.SplitControl.fails_at_atom
#print axioms Audit.generator_support_control

#print axioms Audit.standard_stable_clock_nonempty

namespace Audit.SectionFour
open StablePAM StablePAM.SectionFour

/-- At α=3/2, the compensation has a strictly negative imaginary symbol at frequency +1. -/
theorem positive_frequency_skew :
    (∫ z, compensatedWave z ∂levyMeasure (3/2)).im = -stableNormalization (3/2) := by
  have h := (integral_stable_jump_char (α := 3/2) (by norm_num) (by norm_num) 1).trans
    (normalized_standardStableExponent (α := 3/2) (by norm_num) (by norm_num) 1).symm
  have ht : Real.tan (Real.pi*(3/2)/2) = -1 := by
    rw [show Real.pi*(3/2)/2 = Real.pi-Real.pi/4 by ring,Real.tan_pi_sub,Real.tan_pi_div_four]
  simpa [compensatedWave,standardStableExponent,ht,Complex.mul_im] using congrArg Complex.im h

/-- For a unit linear test every jump remainder vanishes identically, even before compensation. -/
theorem affine_has_no_jump_error (x c : ℝ) : jumpRemainder (fun y : ℝ => y) x c = 0 := by
  simp [jumpRemainder]

/-- This checks the α factor, both tails of the mark measure, and the critical power in one number. -/
theorem mark_cost_at_three_halves :
    (∫⁻ z, ENNReal.ofReal z * min 1 (ENNReal.ofReal z) ∂levyMeasure (3/2)) = 6 := by
  have h := lintegral_mark_min (α := 3/2) (A := 1) (B := 1) (by norm_num) (by norm_num) zero_le_one zero_le_one
  norm_num at h ⊢
  exact h

/-- The positive branch of Theorem 1.2 occurs on an existing model at d=1, α=3/2 and t=1.
At a fixed small positive budget, the terminal distance stays bounded away from zero. -/
theorem positive_wasserstein_branch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ))),
    IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
    ∃ Z : Ω → ℝ, IsDetStableIntegral N P (3/2) (sharpStableAmplitude 1 (3/2) 1 1) Z ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ENNReal.ofReal δ ≤ wassersteinOne (P.map fun ω => fullWindowAverage (3/2) β R 1 (N ω)) (P.map Z) := by
  obtain ⟨Ω,hΩ,P,N,hP,hN,hM⟩ := exists_satisfiesMecke (intensity 1 (3/2))
  letI := hΩ
  letI := hP
  letI := hN
  obtain ⟨c,C,c₀,R₀,hc,hC,hc₀,hR₀,H⟩ := two_sided_wasserstein_stable_noise
    (d := 1) (α := 3/2) (t := 1) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Z,hZ,h⟩ := H hM
  let L := min c₀ 1
  have hL : 0 < L := lt_min hc₀ zero_lt_one
  refine ⟨Ω,hΩ,P,N,hP,hN,hM,Z,hZ,c*L/2,by positivity,?_⟩
  have hdec : Tendsto (fun R : ℝ => C*R^(-(1:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [neg_div,mul_zero] using (tendsto_rpow_neg_atTop (y := (1:ℝ)/2) (by norm_num)).const_mul C
  filter_upwards [eventually_ge_atTop R₀, Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    hdec.eventually_lt_const (show 0 < c*L/2 by positivity)] with R hR hlog hsmall
  let β := (L/Real.log R)^(1/(3/2:ℝ))
  have hl := zero_lt_one.trans_le hlog
  have hb : 0 < β := Real.rpow_pos_of_pos (div_pos hL hl) _
  have hb1 : β ≤ 1 := Real.rpow_le_one (div_nonneg hL.le hl.le) ((div_le_one hl).mpr ((min_le_right _ _).trans hlog)) (by norm_num)
  have he : β^(3/2:ℝ)*Real.log R = L := by
    dsimp only [β]
    rw [← Real.rpow_mul (div_nonneg hL.le hl.le),one_div_mul_cancel (by norm_num : (3/2:ℝ) ≠ 0),Real.rpow_one,div_mul_cancel₀ _ hl.ne']
  have hw := (h hb hb1 hR (he.le.trans (min_le_left _ _))).1
  rw [he] at hw
  exact ⟨β,hb,hb1,(ENNReal.ofReal_le_ofReal (by linarith : c*L/2 ≤ c*L-C*R^(-(1:ℝ)/2))).trans hw⟩

end Audit.SectionFour

#print axioms Audit.SectionFour.positive_frequency_skew
#print axioms Audit.SectionFour.affine_has_no_jump_error
#print axioms Audit.SectionFour.mark_cost_at_three_halves
#print axioms Audit.SectionFour.positive_wasserstein_branch

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
namespace Audit.SharpBudget
open StablePAM StablePAM.SectionFour
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 1 → ℝ))} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity 1 (3/2)))
noncomputable def target := sharpBoxProbabilityLaw 1 (3/2:ℝ) 1 (standardStableLaw (3/2:ℝ) (by norm_num) (by norm_num))

include hN
theorem constant_coupling_fails :
    ¬Tendsto (fun R => fullWindowProbabilityLaw N P (3/2) 1 R 1) atTop (𝓝 target) := by
  intro H
  have Q := (fullWindowLaw_weak_iff (β := fun _ => 1) (B := 1) hN (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Eventually.of_forall (fun _ => ⟨zero_lt_one,le_rfl⟩))).mp H
  simp only [comparisonRate,Real.one_rpow,one_mul] at Q
  exact not_tendsto_atTop_of_tendsto_nhds Q Real.tendsto_log_atTop

theorem inverse_radius_succeeds :
    Tendsto (fun R : ℝ => fullWindowProbabilityLaw N P (3/2) R⁻¹ R 1) atTop (𝓝 target) := by
  apply (fullWindowLaw_weak_iff (β := fun R => R⁻¹) (B := 1) hN (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with R hr
      exact ⟨inv_pos.mpr (zero_lt_one.trans hr),inv_le_one_of_one_le₀ hr.le⟩)).mpr
  apply (tendsto_rpow_mul_log_rpow (by norm_num : -(3/2:ℝ)<0) 1).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp [comparisonRate,Real.inv_rpow hr.le,Real.rpow_neg hr.le]

/-- This coupling itself tends to zero, yet its budget equals one at every R>1. -/
theorem critical_slow_decay_fails :
    Tendsto (fun R : ℝ => (log R)^(-(2/3):ℝ)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun R : ℝ => fullWindowProbabilityLaw N P (3/2) ((log R)^(-(2/3):ℝ)) R 1) atTop (𝓝 target) := by
  have hc : Tendsto (fun R : ℝ => (log R)^(-(2/3):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (tendsto_rpow_neg_atTop (by norm_num : 0<(2/3:ℝ))).comp Real.tendsto_log_atTop
  refine ⟨hc,fun H => ?_⟩
  have Q := (fullWindowLaw_weak_iff (β := fun R => (log R)^(-(2/3):ℝ)) (B := 1) hN (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      filter_upwards [eventually_gt_atTop (1:ℝ), hc.eventually_lt_const zero_lt_one] with R hr hb
      exact ⟨Real.rpow_pos_of_pos (log_pos hr) _,hb.le⟩)).mp H
  have eq : (fun R : ℝ => comparisonRate (3/2) ((log R)^(-(2/3):ℝ)) R) =ᶠ[atTop] (fun _ => (1:ℝ)) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hr
    have hl := Real.log_pos hr
    rw [comparisonRate,←Real.rpow_mul hl.le,show (-(2/3):ℝ)*(3/2) = -1 by norm_num,Real.rpow_neg_one,inv_mul_cancel₀ hl.ne']
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (Q.congr' eq))

#print axioms constant_coupling_fails
#print axioms inverse_radius_succeeds
#print axioms critical_slow_decay_fails
end Audit.SharpBudget

namespace Audit.SharpBudget
open StablePAM
/-- A coupling strictly above one, at two strictly ordered times and a bounded
positive-volume observation window, on a constructed Mecke model. -/
theorem positive_pair_at_coupling_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      0 < P.real {ω | 0 < pairLimitCoefficient (3/2) 2 1 (pairDyadicCutoff (3/2) (7/4))
        (volume.restrict (Metric.ball (0 : Fin 1 → ℝ) 1)) (N ω) (1/4,0,2) (3/4,0,2)} := by
  obtain ⟨Ω,m,P,N,hP,hsf,hN⟩ := exists_poisson 1 (3/2)
  let _ := hP
  let _ := hsf
  exact ⟨Ω,m,P,N,hP,hN,pairLimitCoefficient_pos_probability (β := 2) (p := 7/4) (t := 1)
    hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Metric.ball 0 1) (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one))
    (1/4,0,2) (3/4,0,2) (by norm_num) (by norm_num) (by norm_num)⟩
end Audit.SharpBudget
#print axioms Audit.SharpBudget.positive_pair_at_coupling_two

namespace Audit.SharpBudget
open StablePAM StablePAM.SectionFour

/-- A single centered-field constant covers an actual mark budget of three. -/
theorem centered_cutoff_at_mark_budget_three : ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin 1 → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity 1 (3/2)) →
    ∀ a ∈ Ioc (0:ℝ) 1, ∀ y : ℝ × (Fin 1 → ℝ), 0≤y.1 → y.1≤1 →
    eLpNorm (fun ω => (cutoffSol (3/2) 1 a (exp 2) (N ω) y).toReal-1) (ENNReal.ofReal (3/2)) P ≤
      ENNReal.ofReal (C*(1+(3:ℝ)^(1/(3/2:ℝ)))) := by
  obtain ⟨C,hC,H⟩ := critical_field_centered_bounded (d := 1) (α := 3/2) (p := 7/4) (T := 1) (L := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N _ hN a ha y hy ht
  have hm : (3/2:ℝ)*1^(3/2:ℝ)*log (exp 2) = 3 := by rw [log_exp,Real.one_rpow,mul_one]; norm_num
  simpa only [hm] using H hN zero_lt_one le_rfl ha.1 ha.2 (one_le_exp (by norm_num)) hm.le y hy ht

/-- At radius exp 2 the spatial budget equals two and the mark budget equals eight.
Both exceed one, and the same finite constant controls every positive lower cutoff
and every deterministic time in [0,1] on a constructed Mecke model. -/
theorem cutoff_martingale_above_unit_budget :
    comparisonRate (3/2) 1 (exp 2) = 2 ∧
    (3/2:ℝ)*1^(3/2:ℝ)*log (comparisonCutoff 1 (3/2) (exp 2)) = 8 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      ∃ C : ℝ, ∀ a ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
        eLpNorm (fun ω => compensatedM (3/2) 1 a (comparisonCutoff 1 (3/2) (exp 2)) (exp 2) 1 s (N ω))
          (ENNReal.ofReal (5/4)) P ≤ ENNReal.ofReal C := by
  have hbudget : comparisonRate (3/2) 1 (exp 2) = 2 := by simp [comparisonRate]
  refine ⟨hbudget,?_,?_⟩
  · rw [comparisonCutoff_mark_moment (exp_pos _),hbudget]
    norm_num [comparisonCutoffExponent]
  · obtain ⟨Ω,m,P,N,hP,hsf,hN⟩ := exists_poisson 1 (3/2)
    let _ := hP
    let _ := hsf
    obtain ⟨C,_,H⟩ := compensatedM_comparisonCutoff_uniform_Lq (d := 1) (α := 3/2) (q := 5/4) (t := 1) (L := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨Ω,m,P,N,hP,hN,C,?_⟩
    intro a ha s hs
    exact H zero_lt_one le_rfl (one_le_exp (by norm_num)) ha.1 ha.2 hbudget.le hs.1 hs.2 hN

end Audit.SharpBudget
#print axioms Audit.SharpBudget.cutoff_martingale_above_unit_budget

#print axioms Audit.SharpBudget.centered_cutoff_at_mark_budget_three

namespace Audit.SharpBudget
open Real StablePAM StablePAM.SectionFour

/-- Direct finite-budget comparison at d=1, α=3/2, p=7/4 and t=1, on an existing
Mecke model. The spatial budget stays at two and the cutoff mark budget at eight.
For the smoothed absolute-value test, T₁ stays positive while T₂ tends uniformly
to zero across all lower mark cutoffs. -/
theorem direct_comparison_at_budget_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ᶠ R : ℝ in atTop,
        let β := (2/log R)^(2/3:ℝ)
        let b := comparisonCutoff 1 (3/2) R
        let g := windowStableGenerator 1 (3/2) R 1 (standardStableLaw (3/2) (by norm_num) (by norm_num)) abs
        0<β ∧ β≤1 ∧ R^(-(1/2:ℝ))≤β ∧ comparisonRate (3/2) β R=2 ∧ (3/2:ℝ)*β^(3/2:ℝ)*log b=8 ∧
        ∀ a∈Ioc (0:ℝ) 1, δ ≤ comparisonT1 N P (3/2) β a b R 1 g ∧
          |comparisonT2 N P (3/2) β a b R 1 g| ≤ C*R^(-(1/3:ℝ)) ∧ C*R^(-(1/3:ℝ)) < δ/2 := by
  obtain ⟨Ω,m,P,N,hP,hsf,hN⟩ := exists_poisson 1 (3/2)
  letI := hP
  letI := hsf
  let μ : Measure ℝ := standardStableLaw (3/2) (by norm_num) (by norm_num)
  have hμ : IsStandardStableLaw (3/2) μ := isStandardStableLaw_standardStableLaw (by norm_num) (by norm_num)
  have hf : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  obtain ⟨K,hK,hwindow⟩ := windowComparisonBounds_uniform (d := 1) (by decide) hμ (by norm_num) (by norm_num)
  obtain ⟨C,hC,H₂⟩ := comparisonT2_rate_bounded (d := 1) (α := 3/2) (p := 7/4) (t := 1) (Λ := 8)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK (by norm_num)
  obtain ⟨R₀,δ,hR₀,hδ,H₁⟩ := comparisonT1_lower_bounded (d := 1) (α := 3/2) (p := 7/4) (t := 1) (Λ := 8)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Ω,m,P,N,hP,hsf,hN,δ,C,hδ,hC,?_⟩
  have hdec := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/2:ℝ))).const_mul (4:ℝ)
  have herr := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/3:ℝ))).const_mul C
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop (windowClockRadius 1 (3/2) 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 2, hdec.eventually_lt_const (by norm_num : (4:ℝ)*0<2),
    herr.eventually_lt_const (by simpa using half_pos hδ : C*0<δ/2)] with R hR hclk hlog hsmall hcross
  let β := (2/log R)^(2/3:ℝ)
  let b := comparisonCutoff 1 (3/2) R
  let g := windowStableGenerator 1 (3/2) R 1 μ abs
  have hR1 := hR₀.trans hR
  have hR0 := zero_lt_one.trans_le hR1
  have hl : 0<log R := by linarith
  have hb : 0<β := rpow_pos_of_pos (div_pos (by norm_num) hl) _
  have hb1 : β≤1 := rpow_le_one (div_nonneg (by norm_num) hl.le) ((div_le_one hl).mpr hlog) (by norm_num)
  have hr : comparisonRate (3/2) β R=2 := by
    unfold comparisonRate β
    rw [←Real.rpow_mul (div_nonneg (by norm_num) hl.le),show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one,div_mul_cancel₀ _ hl.ne']
  have hm : (3/2:ℝ)*β^(3/2:ℝ)*log b=8 := by
    rw [show b=comparisonCutoff 1 (3/2) R from rfl,comparisonCutoff_mark_moment hR0,hr]
    norm_num [comparisonCutoffExponent]
  have hbranch : R^(-(1/2:ℝ)) ≤ β := by
    by_contra! hx
    have H := rate_le_of_small_branch (α := 3/2) (by norm_num) hb.le hR0 hR1
      (show β≤R^(-(3/(4*(3/2:ℝ)))) by norm_num; exact hx.le)
    rw [hr] at H
    exact (not_lt_of_ge H) (by simpa only [neg_div] using hsmall)
  refine ⟨hb,hb1,hbranch,hr,hm,?_⟩
  intro a hcut
  have Hpos := H₁ (R := R) (β := β) (b := b) hR hb hb1 hcut.1 hcut.2 rfl
    (by norm_num; exact hbranch) hm.le hN
  change δ*(β^(3/2:ℝ)*log R) ≤ comparisonT1 N P (3/2) β a b R 1 g at Hpos
  change β^(3/2:ℝ)*log R=2 at hr
  rw [hr] at Hpos
  have hB := hwindow hclk hf
  have hme : Measurable (Function.uncurry g) := measurable_generator_of_continuous
    (continuous_windowStableTest (d := 1) (t := 1) (by decide) hμ (by norm_num) (by norm_num) hR0 hf)
  have hLip (s : ℝ) (hs : s∈Ioo 0 1) (x y : ℝ) : |g s x-g s y| ≤ K*(1-s)^(-1:ℝ)*|x-y| := by
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (mul_nonneg hK (rpow_nonneg (sub_nonneg.mpr hs.2.le) _))] using
      (hB.generatorLip s hs).dist_le_mul x y
  have HT₂ := H₂ hb hb1 hcut.1 hcut.2 (comparisonCutoff_ge_one (by norm_num) hR1) hm.le hR0 g hme hB.generator hLip hN
  have he : (-(1:ℝ)*((3/2)-1)/(3/2))= -(1/3:ℝ) := by norm_num
  change |comparisonT2 N P (3/2) β a b R 1 g| ≤ C*β*R^(-(1:ℝ)*((3/2)-1)/(3/2)) at HT₂
  rw [he] at HT₂
  exact ⟨(by linarith only [hδ] : δ≤δ*2).trans Hpos,
    HT₂.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hb1) (rpow_nonneg hR0.le _)),hcross⟩

end Audit.SharpBudget
#print axioms Audit.SharpBudget.direct_comparison_at_budget_two

open Real StablePAM
namespace Audit.PointSourceChaos

/-- At d=2, α=4/3, p=3/2 the ordered-time factor for a single
integrator is B(1/2,1/2)=π. This tests the extra heat bridge at the source. -/
theorem first_chaos_gamma_factor :
    smallKernelChaosConstant 2 (4/3) (3/2) 1 1 =
      (poissonMomentCost (3/2) * heatChaosHp 2 (3/2) * 8 * Real.pi)^(2/3:ℝ) := by
  have hg : heatChaosGamma 2 (3/2) = 1/2 := by norm_num [heatChaosGamma]
  rw [smallKernelChaosConstant,hg]
  norm_num [Real.Gamma_one_half_eq, Real.sq_sqrt (le_of_lt Real.pi_pos),Real.Gamma_one]
  congr 1
  ring
end Audit.PointSourceChaos

#print axioms Audit.PointSourceChaos.first_chaos_gamma_factor

namespace Audit.PointSourceChaos
/-- A strict improvement at order two for two distinct, positive cutoffs on a
constructed Mecke model. The common Gaussian/Gamma factor is positive and finite. -/
theorem second_chaos_cutoff_difference :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 2 → ℝ))),
      IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 2 (4/3)) ∧
      let C := ENNReal.ofReal ((1/2:ℝ)^(1/9:ℝ)) *
        (ENNReal.ofReal (smallKernelChaosConstant 2 (4/3) (3/2) 1 2) * heat 1 (0 : Fin 2 → ℝ) 0)
      0 < C ∧ C < ∞ ∧
      eLpNorm (fun ω => smallKernelChaos (4/3) 1 (1/4) 1 0 0 2 (1,0) (N ω) -
        smallKernelChaos (4/3) 1 (1/2) 1 0 0 2 (1,0) (N ω)) (ENNReal.ofReal (3/2)) P ≤
        ENNReal.ofReal ((2:ℝ)^(2/3:ℝ))*C ∧ ENNReal.ofReal ((2:ℝ)^(2/3:ℝ))*C < 2*C := by
  obtain ⟨Ω,m,P,N,hP,hsf,hN⟩ := exists_poisson 2 (4/3)
  let _ := hP
  let _ := hsf
  refine ⟨Ω,m,P,N,hP,hsf,hN,?_⟩
  let C := ENNReal.ofReal ((1/2:ℝ)^(1/9:ℝ)) *
        (ENNReal.ofReal (smallKernelChaosConstant 2 (4/3) (3/2) 1 2) * heat 1 (0 : Fin 2 → ℝ) 0)
  have hg : heatChaosGamma 2 (3/2) = 1/2 := by norm_num [heatChaosGamma]
  have hcoef : 0 < smallKernelChaosConstant 2 (4/3) (3/2) 1 2 := by
    unfold smallKernelChaosConstant
    rw [hg]
    apply Real.rpow_pos_of_pos
    have H := heatChaosHp_pos (d := 2) (p := 3/2) (by norm_num)
    have K : 0 < poissonMomentCost (3/2) := by unfold poissonMomentCost; positivity
    have hg1 := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)
    have hg2 := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<((2:ℕ)+1)*(1/2:ℝ))
    positivity
  have hC : 0<C := by
    apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hcoef).ne' (heat_ne_zero zero_lt_one _ _)
  have hfin : C ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (heat_ne_top _ _ _))
  refine ⟨hC,hfin.lt_top,?_,?_⟩
  · have H := smallKernelChaos_difference_eLpNorm_le hN (β := 1) (p := 3/2) (a' := 1/4)
      (a := 1/2) (b := 1) (l := 0) (T := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (0 : Fin 2 → ℝ) 2 (1,0) (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat,one_pow,one_mul,sub_zero] at H
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _),mul_assoc] at H
    exact H
  · apply ENNReal.mul_lt_mul_left hC.ne' hfin
    have H := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by norm_num : (2/3:ℝ)<1)
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<2)).mpr (by simpa using H)
end Audit.PointSourceChaos

#print axioms Audit.PointSourceChaos.second_chaos_cutoff_difference

namespace Audit.SpatialSplice
open StablePAM StablePAM.SectionFour

/-- On a constructed noise at d=1, α=3/2 and β=1, neighboring unit blocks
have independent full solution fields. Every block retains exactly the original
noise inside its open interval, uses its own copy on the entire complement
(including the endpoints), and preserves the original full field law. -/
theorem neighboring_unit_blocks :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ)))
      (hP : IsProbabilityMeasure P),
      letI := hP
      let Q := spatialSpliceLaw (Fin 1 → ℤ) P
      let M := spatialBlockNoise N 1
      let U := fun j ω q => uStar (3/2) 1 (M j ω) q
      IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      IndepFun (U 0) (U 1) Q ∧
      ∀ j : Fin 1 → ℤ, Q.map (U j) = P.map (fun ω q => uStar (3/2) 1 (N ω) q) ∧
        ∀ w : Ω × ((Fin 1 → ℤ) → Ω),
          let A := spatialAtomSet (spatialBlockOpenCell 1 j)
          (M j w).restrict A = (N w.1).restrict A ∧
          (M j w).restrict Aᶜ = (N (w.2 j)).restrict Aᶜ := by
  obtain ⟨Ω,m,P,N,hP,hS,hN⟩ := exists_poisson 1 (3/2)
  let _ := hP
  let _ := hS
  have H := spatialBlockNoise_solution_laws (β := 1) hN (b := 1) zero_lt_one
  have h01 : (0 : Fin 1 → ℤ) ≠ 1 := by
    intro h
    have H := congrFun h (0 : Fin 1)
    norm_num at H
  refine ⟨Ω,m,P,N,hP,hS,hN,H.1.indepFun h01,fun j => ⟨H.2 j,?_⟩⟩
  intro w
  refine ⟨spatialSplicedNoise_restrict N _ _ j w,?_⟩
  have hA := measurableSet_spatialAtomSet (measurableSet_spatialBlockOpenCell 1 j)
  simp [spatialBlockNoise,spatialSplicedNoise_apply,Measure.restrict_add,Measure.restrict_restrict hA.compl]

/-- A nonempty parameter regime in which the actual block approximation converges
on a single extension as the radius grows through the real numbers. -/
theorem fixed_coupling_block_limit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ)))
      (hP : IsProbabilityMeasure P),
      letI := hP
      IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      Tendsto (fun R : ℝ => ∫ ω, |fullWindowAverage (3/2) 1 R 1 (N ω.1) -
        spatialSplicedBlockSum N (3/2) 1 1 R (R^(1/2:ℝ)) (spatialBlockRadius 1 1 R) ω|
        ∂spatialSpliceLaw (Fin 1 → ℤ) P) atTop (𝓝 0) := by
  obtain ⟨Ω,m,P,N,hP,hS,hN⟩ := exists_poisson 1 (3/2)
  let _ := hP
  let _ := hS
  refine ⟨Ω,m,P,N,hP,hS,hN,?_⟩
  apply tendsto_spatialSplicedBlockSum_error (q := 4/3) (B := 1) (β := fun _ => 1) hN
    (by decide) (by norm_num) (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) tendsto_id (Eventually.of_forall fun _ => ⟨zero_lt_one,le_rfl⟩)
  simpa [comparisonRate] using Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)

end Audit.SpatialSplice

namespace Audit.LargeFirst
open StablePAM

/-- Exercise the actual signed coefficient with mark budget three and the
empty-band endpoint, on the same constructed stable noise. -/
theorem finite_band_first_coefficient :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ)))
      (hP : IsProbabilityMeasure P),
      letI := hP
      IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
        (3/2:ℝ) * (1:ℝ)^(3/2:ℝ) * Real.log (Real.exp 2) = 3 ∧
        eLpNorm (firstLargeCoefficient N (3/2) 1 (1/2) (Real.exp 2) (1,0)) (ENNReal.ofReal (3/2)) P ≤
          ENNReal.ofReal (firstLargeNormConstant 1 (3/2) 1 * (3:ℝ)^(2/3:ℝ)) ∧
        (∀ᵐ ω ∂P, firstLargeCoefficient N (3/2) 1 (1/2) 1 (1,0) ω = 0) := by
  obtain ⟨Ω,m,P,N,hP,hS,hN⟩ := exists_poisson 1 (3/2)
  let _ := hP
  let _ := hS
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h (b : ℝ) (hb : 1≤b) := firstLargeCoefficient_eLpNorm_le hN (by norm_num)
    (by norm_num) (by norm_num) (β := 1) zero_le_one le_rfl (a := 1/2) (by norm_num)
    (by norm_num) hb (t := 1) zero_le_one (T := 1) le_rfl 0
  refine ⟨Ω,m,P,N,hP,hS,hN,by norm_num,?_,?_⟩
  · convert h (Real.exp 2) he using 1; norm_num
  · have hr := firstLargeCoefficient_moment hN (by norm_num) (by norm_num) (by norm_num)
      (β := 1) zero_le_one le_rfl (a := 1/2) (by norm_num) (by norm_num) (b := 1) le_rfl
      (t := 1) zero_le_one (T := 1) le_rfl 0
    have hz : (∫⁻ ω, ‖firstLargeCoefficient N (3/2) 1 (1/2) 1 (1,0) ω‖ₑ^(3/2:ℝ) ∂P) = 0 :=
      le_antisymm (by simpa using hr) bot_le
    obtain ⟨v,u,hv,_⟩ := (cutoffSol_compensated_mark_expansion hN (by norm_num) (β := 1) zero_le_one
      (a := 1/2) (by norm_num) (by norm_num) (b := 1) le_rfl (1,0) zero_le_one).2.2
    have hm : AEStronglyMeasurable (firstLargeCoefficient N (3/2) 1 (1/2) 1 (1,0)) P :=
      (Lp.aestronglyMeasurable (v 1)).congr (hv 1)
    filter_upwards [(lintegral_eq_zero_iff' (hm.aemeasurable.eNorm.pow_const (3/2:ℝ))).mp hz] with ω hh
    simpa [ENNReal.rpow_eq_zero_iff, show (0:ℝ)<3/2 by norm_num] using hh

end Audit.LargeFirst

namespace Audit.LargeOrders
open StablePAM Real
attribute [local irreducible] cutoffLargeCoefficient cutoffSol

/-- Past order one, the critical mark budget can exceed one. On a constructed model
the second-order bound has the nonzero denominator Γ(5/2)^(2/3), with mark budget
exactly three and the actual signed series has mean one. On the same model every
positive-order coefficient vanishes on the
empty large band, while the zeroth coefficient is one if both bands are empty. -/
theorem order_two_above_unit_and_empty_band :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 1 (3/2)) ∧
      (3/2:ℝ)*1^(3/2:ℝ)*Real.log (Real.exp 2)=3 ∧
      (1:ℝ)<3 ∧ 0 < largeOrderNormBase 1 (3/2) 1 ∧ 0 < largeOrderNormRate 1 (3/2) 1 ∧ 0 < (3*Real.sqrt Real.pi/4:ℝ)^(2/3:ℝ) ∧
      Real.Gamma (1+2*heatChaosGamma 1 (3/2))=3*Real.sqrt Real.pi/4 ∧
      eLpNorm (cutoffLargeCoefficient N (3/2) 1 (1/2) (Real.exp 2) 2 (1,0)) (ENNReal.ofReal (3/2)) P ≤
        ENNReal.ofReal (largeOrderNormBase 1 (3/2) 1 *
          (largeOrderNormRate 1 (3/2) 1 * (3:ℝ)^(2/3:ℝ))^2 / (3*Real.sqrt Real.pi/4)^(2/3:ℝ)) ∧
      (∫ ω, ∑' n, cutoffLargeCoefficient N (3/2) 1 (1/2) (Real.exp 2) n (1,0) ω ∂P) = 1 ∧
      (∀ ω, cutoffLargeCoefficient N (3/2) 1 1 1 0 (1,0) ω = 1) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, cutoffLargeCoefficient N (3/2) 1 (1/2) 1 (n+1) (1,0) ω = 0 := by
  obtain ⟨Ω,m,P,N,hP,hsf,hN⟩ := exists_poisson 1 (3/2)
  let _ := hP
  let _ := hsf
  have hm : (3/2:ℝ)*1^(3/2:ℝ)*Real.log (Real.exp 2) = 3 := by norm_num
  have hG : Real.Gamma (1+2*heatChaosGamma 1 (3/2)) = 3*Real.sqrt Real.pi/4 := by
    have hg : heatChaosGamma 1 (3/2) = 3/4 := by norm_num [heatChaosGamma]
    rw [hg,show 1+(2:ℝ)*(3/4) = (1/2+1)+1 by norm_num,
      Real.Gamma_add_one (show ((1/2:ℝ)+1) ≠ 0 by norm_num),
      Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),Real.Gamma_one_half_eq]
    ring
  have hbase : 0 < largeOrderNormBase 1 (3/2) 1 :=
    Real.rpow_pos_of_pos (largeOrderFactorConstant_pos ..) _
  have hrate : 0 < largeOrderNormRate 1 (3/2) 1 := by
    unfold largeOrderNormRate
    apply Real.rpow_pos_of_pos
    have hg : 0 < heatChaosGamma 1 (3/2) := by norm_num [heatChaosGamma]
    have hmom : 0 < poissonMomentCost (3/2) := by unfold poissonMomentCost; positivity
    positivity [Real.Gamma_pos_of_pos hg,largeOrderFactorConstant_pos 1 (3/2) 1,
      heatChaosHp_pos (d := 1) (p := 3/2) (by norm_num)]
  refine ⟨Ω,m,P,N,hP,hsf,hN,hm,by norm_num,hbase,hrate,by positivity [Real.pi_pos],hG,?_,?_,?_,?_⟩
  · have H := cutoffLargeCoefficient_eLpNorm_le hN (by norm_num) (by norm_num) (by norm_num)
      (β := 1) zero_le_one le_rfl (a := 1/2) (by norm_num) (by norm_num) (b := Real.exp 2)
      (Real.one_le_exp (by norm_num)) (t := 1) zero_le_one (T := 1) le_rfl (0 : Fin 1 → ℝ) 2
    simpa only [hm,Nat.cast_ofNat,hG,show (1/(3/2):ℝ)=2/3 by norm_num] using H
  · have hb : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hab : (1/2:ℝ) ≤ Real.exp 2 := le_trans (by norm_num : (1/2:ℝ)≤1) hb
    have hs := ae_hasSum_cutoffLargeCoefficient hN (by norm_num) (β := 1) zero_le_one
      (a := 1/2) (by norm_num) (by norm_num) hb (1,0) zero_le_one
    rw [integral_congr_ae (hs.mono fun ω h => h.tsum_eq)]
    have hmK : Measurable fun ω => cutoffSol (3/2) 1 (1/2) (Real.exp 2) (N ω) (1,0) :=
      (measurable_cutoffSol (N := N) (α := (3/2:ℝ)) (β := 1) (a := 1/2) (b := Real.exp 2)).comp
        (measurable_const.prodMk measurable_id)
    rw [integral_toReal hmK.aemeasurable
      (ae_cutoffSol_lt_top hN (by norm_num) zero_le_one (by norm_num) hab zero_le_one 0),
      lintegral_cutoffSol hN (by norm_num) zero_le_one (by norm_num) hab zero_le_one,ENNReal.toReal_one]
  · intro ω
    simp [cutoffLargeCoefficient,signedLargeTerm,timeFactor,largePositiveTerm_zero,mass,markSet,sol_zero]
  · apply ae_all_iff.mpr
    intro n
    have H := cutoffLargeCoefficient_eLpNorm_le hN (by norm_num) (by norm_num) (by norm_num)
      (β := 1) zero_le_one le_rfl (a := 1/2) (by norm_num) (by norm_num) (b := 1) le_rfl
      (t := 1) zero_le_one (T := 1) le_rfl (0 : Fin 1 → ℝ) (n+1)
    have hz : eLpNorm (cutoffLargeCoefficient N (3/2) 1 (1/2) 1 (n+1) (1,0)) (ENNReal.ofReal (3/2)) P = 0 :=
      le_antisymm (by simpa [Real.zero_rpow (by norm_num : (3/2:ℝ)⁻¹≠0)] using H) bot_le
    exact (eLpNorm_eq_zero_iff (by norm_num : ENNReal.ofReal (3/2:ℝ) ≠ 0)).mp hz
end Audit.LargeOrders

#print axioms Audit.LargeOrders.order_two_above_unit_and_empty_band
