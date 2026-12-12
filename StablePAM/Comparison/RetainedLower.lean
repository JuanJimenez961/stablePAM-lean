import StablePAM.Comparison.RetainedCoefficients
import StablePAM.Comparison.RetainedField

/-! The retained-atom estimate in the large-coupling branch of Section 4. -/
open MeasureTheory ProbabilityTheory Set Real ENNReal
namespace StablePAM.SectionFour

/-- Uniform truncated convexity lower bound in the branch β ≥ R^(-3/(4α)).
The constants precede the choices of scale, cutoffs, observation point and noise. -/
theorem retained_compensatedM_large_branch_bounded {d : ℕ} {α p t Λ : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hΛ : 0≤Λ) :
    ∃ R₀ K c₂ : ℝ, 1 ≤ R₀ ∧ 1 ≤ K ∧ 0 < c₂ ∧
    ∀ {R β a b : ℝ}, R₀ ≤ R → 0 < β → β ≤ 1 → 0 < a → a ≤ 1 →
      b = R ^ ((d:ℝ)/α + 1/(α-1)) → R ^ (-(3/(4*α))) ≤ β → α*β^α*log b ≤ Λ →
    ∀ (q : ℝ × (Fin d → ℝ)), q.1 ∈ Icc (t/2) (3*t/4) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      c₂*(β^α*log R) ≤ ∫ ω in {ω | |compensatedM α β a b R t q.1 (N ω)| ≤ K},
        markPsi α (cutoffSol α β a b (N ω) q).toReal ∂P := by
  obtain ⟨J,_,hfirst⟩ := compensatedM_uniform_L1_bounded hα hp hp2 hpd ht hΛ
  let c := retainedCoefficient d α t
  let K₀ := max 2 (2/c)
  let ι := 1/(8*α)
  let D := coefficientCost d α p t
  let R₀ := max 1 (max (exp (2*log K₀/ι)) (exp (4*D*(max 1 Λ))))
  let K := max 16 (16*J)
  let c₂ := (markPsi α 2 / 2^α * c^α) / 2 * (t/8) * 2^d * α * (ι/2)
  have hc : 0 < c := retainedCoefficient_pos ht
  have hα0 := zero_lt_one.trans hα
  have hι : 0 < ι := by dsimp [ι]; positivity
  have hK₀ : 1 ≤ K₀ := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hK₀pos := zero_lt_one.trans_le hK₀
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity [markPsi_constant_pos hα]
  refine ⟨R₀,K,c₂,le_max_left _ _,(by norm_num : (1:ℝ) ≤ 16).trans (le_max_left _ _),hc₂,?_⟩
  intro R β a b hR₀ hβ hβ1 ha ha1 hb hbranch hlog q hq Ω _ P _ N _ hN
  have hR := (le_max_left 1 _).trans hR₀
  have hRpos := zero_lt_one.trans_le hR
  have hexp : exp (2*log K₀/ι) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR₀)
  have hcost : 4*D*(max 1 Λ) ≤ log R := (Real.le_log_iff_exp_le hRpos).mpr
    ((le_max_right _ _).trans ((le_max_right _ _).trans hR₀))
  have hband : K₀ ≤ R^ι := by
    apply (Real.log_le_log_iff hK₀pos (Real.rpow_pos_of_pos hRpos _)).mp
    rw [Real.log_rpow hRpos]
    have h := (div_le_iff₀ hι).mp ((Real.le_log_iff_exp_le hRpos).mpr hexp)
    linarith [Real.log_nonneg hK₀]
  have hRb : R ≤ b := by
    rw [hb]
    have hden : 0 < α-1 := sub_pos.mpr hα
    have he : 1 ≤ 1/(α-1) := (one_le_div hden).mpr (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
      (he.trans (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg d) hα0.le)))
  have hbudget : D*β^p ≤ 1/4 := by
    have hbp := Real.rpow_le_rpow_of_exponent_ge hβ hβ1 hp.le
    have h := mul_le_mul hcost hbp (Real.rpow_nonneg hβ.le p) (Real.log_nonneg hR)
    have hlogb := Real.log_le_log hRpos hRb
    have hscale := mul_le_mul (le_mul_of_one_le_left (Real.rpow_nonneg hβ.le α) hα.le)
      hlogb (Real.log_nonneg hR) (mul_nonneg hα0.le (Real.rpow_nonneg hβ.le α))
    have hJ : 0<max 1 Λ := zero_lt_one.trans_le (le_max_left ..)
    apply (le_of_mul_le_mul_right (a := max 1 Λ) _ hJ)
    calc
      (D*β^p)*max 1 Λ = (4*D*max 1 Λ*β^p)/4 := by ring
      _ ≤ (max 1 Λ)/4 := div_le_div_of_nonneg_right ((h.trans_eq (mul_comm _ _)).trans (hscale.trans (hlog.trans (le_max_right ..)))) (by norm_num)
      _ = _ := by ring
  have hfit : R ^ (7/(8*α)) ≤ b := by
    rw [hb]
    apply Real.rpow_le_rpow_of_exponent_le hR
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hsmall : 7/(8*α) ≤ (d:ℝ)/α := by field_simp [hα0.ne']; linarith
    exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  have hthreshold : 2 ≤ c*K₀ := by
    have h := (div_le_iff₀ hc).mp (le_max_right 2 (2/c))
    simpa only [mul_comm] using h
  have hpath := retained_pathwise hN hα hβ hβ1 ht hRpos ha ha1 hK₀ hband
    ((retained_mark_scale hd hR hα0 hbranch).1.trans hfit) hthreshold hq
  have hm := hfirst hβ hβ1 hRpos ha ha1 (hR.trans hRb) hlog (show 0 ≤ q.1 by linarith [hq.1])
    (show q.1≤t by linarith [hq.2]) hN
  have H := retained_compensatedM_manuscript_of_firstMoment hN hd hα hβ hβ1 ht hR hc ha ha1 hb hbranch
    hq hp hp2 hpd hm hK₀ hband hpath (ae_of_all _ (fun z hw => by
      obtain ⟨hr,_,_,_⟩ := retainedWeight_support hα0 hw
      exact (retainedGood_failure hN hα hβ.le ha ha1 hp hp2 hpd q z
        (by linarith [hr.1]) (by linarith [hr.2,hq.1]) (by linarith [hq.2] : q.1 ≤ t)).trans hbudget))
  exact H.2.2 hexp

/-- The unit-budget retained-event estimate. -/
theorem retained_compensatedM_large_branch {d : ℕ} {α p t : ℝ} (hd : 1 ≤ d) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) :
    ∃ R₀ K c₂ : ℝ, 1 ≤ R₀ ∧ 1 ≤ K ∧ 0 < c₂ ∧
    ∀ {R β a b : ℝ}, R₀ ≤ R → 0 < β → β ≤ 1 → 0 < a → a ≤ 1 →
      b = R ^ ((d:ℝ)/α + 1/(α-1)) → R ^ (-(3/(4*α))) ≤ β → α*β^α*log b ≤ 1 →
    ∀ (q : ℝ × (Fin d → ℝ)), q.1 ∈ Icc (t/2) (3*t/4) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      c₂*(β^α*log R) ≤ ∫ ω in {ω | |compensatedM α β a b R t q.1 (N ω)| ≤ K},
        markPsi α (cutoffSol α β a b (N ω) q).toReal ∂P :=
  retained_compensatedM_large_branch_bounded hd hα hp hp2 hpd ht zero_le_one

end StablePAM.SectionFour
