import StablePAM.Solution.FieldConvolution
import Mathlib.Topology.Algebra.Order.Floor

/-! First-moment uniqueness for the compensated finite-mass equation. -/
open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology
namespace StablePAM

variable {d : ℕ}
local notation "Space" => Fin d → ℝ
local notation "Point" => ℝ × (Fin d → ℝ)

/-- The factorial Volterra iteration on a finite horizon. Only a bound on the
first moment is needed, and the constant may depend on the horizon. -/
theorem eq_zero_of_heat_volterra {D : Point → ℝ≥0∞} {T C K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ q, 0 ≤ q.1 → q.1 ≤ T → D q ≤ ENNReal.ofReal C)
    (hstep : ∀ q, 0 ≤ q.1 → q.1 ≤ T → D q ≤ ENNReal.ofReal K *
      ∫⁻ s in Ioo 0 q.1, ∫⁻ y, heat (q.1-s) q.2 y * D (s,y))
    (q : Point) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) : D q = 0 := by
  let A := fun (n : ℕ) (t : ℝ) => ENNReal.ofReal C * ENNReal.ofReal K ^ n *
    ENNReal.ofReal (max (t-0) 0 ^ n / n.factorial)
  have h (n : ℕ) : ∀ q : Point, 0 ≤ q.1 → q.1 ≤ T → D q ≤ A n q.1 := by
    induction n with
    | zero => intro q hq ht; simpa [A] using hbound q hq ht
    | succ n ih =>
      intro q hq ht
      apply (hstep q hq ht).trans
      calc
        _ ≤ ENNReal.ofReal K * ∫⁻ s in Ioo 0 q.1, A n s := by
          refine mul_le_mul' le_rfl ?_
          apply setLIntegral_mono' measurableSet_Ioo
          intro s hs
          calc
            _ ≤ ∫⁻ y, heat (q.1-s) q.2 y * A n s :=
              lintegral_mono fun y => mul_le_mul' le_rfl (ih (s,y) hs.1.le (hs.2.le.trans ht))
            _ = A n s := by
              rw [lintegral_mul_const' _ _ (by simp [A,ENNReal.mul_ne_top]),heat_lintegral_eq_one
                (sub_pos.mpr hs.2),one_mul]
        _ = A (n+1) q.1 := by
          dsimp only [A]
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_ne_top]),lintegral_Ioo_pow,pow_succ]
          ring
  have he (n : ℕ) : A n q.1 = ENNReal.ofReal C * ENNReal.ofReal ((K*q.1)^n/n.factorial) := by
    simp only [A,sub_zero,max_eq_left hq,mul_assoc,mul_pow]
    rw [← ENNReal.ofReal_pow hK,← ENNReal.ofReal_mul (pow_nonneg hK n)]
    congr 2
    ring
  have hz := (ENNReal.continuous_ofReal.tendsto 0).comp
    (FloorSemiring.tendsto_pow_div_factorial_atTop (K*q.1))
  have hlim := ENNReal.Tendsto.const_mul hz (Or.inr ENNReal.ofReal_ne_top :
    ENNReal.ofReal 0 ≠ 0 ∨ ENNReal.ofReal C ≠ ∞)
  simp only [ENNReal.ofReal_zero,mul_zero] at hlim
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n => he n ▸ h n q hq ht))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}
  {w : ℝ → ℝ≥0∞} {c T : ℝ}
  {F G : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ}

private lemma integrable_fieldLink_of_bound (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hF : Measurable (uncurry F)) (hpred : ∀ u z m, u.1 ≤ z.1 → F u (m + Measure.dirac z) = F u m)
    {B : ℝ} (hb : ∀ q, 0 ≤ q.1 → q.1 ≤ T → ∫⁻ ω, ‖F q (N ω)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (q : ℝ × (Fin d → ℝ)) (ht : q.1 ≤ T) :
    ∀ᵐ ω ∂P, Integrable (fun z => fieldLink w 0 q F z (N ω)) (N ω) ∧
      Integrable (fun z => fieldLink w 0 q F z (N ω)) (intensity d α) := by
  apply ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) (measurable_fieldLink hw 0 q hF)
    (by simp) (isPredictableFun_fieldLink w 0 q hpred)
  have h := lintegral_fieldLink_le (N := N) (P := P) (α := α) hw 0 q hF zero_lt_one
  simp only [ENNReal.rpow_one,hm] at h
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal c * ∫⁻ s in Ioo 0 q.1, ENNReal.ofReal B)
  · simp [Real.volume_Ioo,ENNReal.mul_ne_top]
  apply h.trans
  refine mul_le_mul' le_rfl ?_
  · apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    calc
      _ ≤ ∫⁻ y, heat (q.1-s) q.2 y * ENNReal.ofReal B :=
        lintegral_mono fun y => mul_le_mul' le_rfl (hb (s,y) hs.1.le (hs.2.le.trans ht))
      _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,heat_lintegral_eq_one
                    (sub_pos.mpr hs.2),one_mul]

/-- Two solutions of the same finite-mass mild equation agree at every fixed
point almost surely. Both fields may be signed. The first-moment bounds and the
equations are needed only up to the chosen horizon. -/
theorem ae_eq_of_cutoff_mild (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hF : Measurable (uncurry F)) (hG : Measurable (uncurry G))
    (hpF : ∀ u z m, u.1 ≤ z.1 → F u (m + Measure.dirac z) = F u m)
    (hpG : ∀ u z m, u.1 ≤ z.1 → G u (m + Measure.dirac z) = G u m)
    {B : ℝ} (hB : 0 ≤ B)
    (hbF : ∀ q, 0 ≤ q.1 → q.1 ≤ T → ∫⁻ ω, ‖F q (N ω)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (hbG : ∀ q, 0 ≤ q.1 → q.1 ≤ T → ∫⁻ ω, ‖G q (N ω)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (g : (ℝ × (Fin d → ℝ)) → ℝ)
    (heF : ∀ q, 0 ≤ q.1 → q.1 ≤ T → ∀ᵐ ω ∂P,
      F q (N ω) = g q + compInt (fieldLink w 0 q F) (intensity d α) (N ω))
    (heG : ∀ q, 0 ≤ q.1 → q.1 ≤ T → ∀ᵐ ω ∂P,
      G q (N ω) = g q + compInt (fieldLink w 0 q G) (intensity d α) (N ω))
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) : ∀ᵐ ω ∂P, F q (N ω) = G q (N ω) := by
  let H := fun u m => F u m - G u m
  have hH : Measurable (uncurry H) := hF.sub hG
  have hpH (u z m) (hz : u.1 ≤ z.1) : H u (m + Measure.dirac z) = H u m := by
    simp only [H,hpF _ _ _ hz,hpG _ _ _ hz]
  have mF (u) : Measurable fun ω => F u (N ω) := hF.comp (measurable_const.prodMk N.measurable)
  have mH (u) : Measurable fun ω => H u (N ω) := hH.comp (measurable_const.prodMk N.measurable)
  let D := fun u => ∫⁻ ω, ‖H u (N ω)‖ₑ ∂P
  have hD : D q = 0 := by
    apply eq_zero_of_heat_volterra (K := 2*c) (C := B+B) (T := T) (by positivity) _ _ q hq ht
    · intro u hu hT
      dsimp only [D,H]
      rw [ENNReal.ofReal_add hB hB]
      apply (lintegral_mono (fun ω => (eNorm_sub_le : ‖F u (N ω)-G u (N ω)‖ₑ ≤ _))).trans
      rw [lintegral_add_left (mF u).eNorm]
      exact add_le_add (hbF u hu hT) (hbG u hu hT)
    · intro u hu hT
      have he : ∀ᵐ ω ∂P, H u (N ω) = compInt (fieldLink w 0 u H) (intensity d α) (N ω) := by
        filter_upwards [heF u hu hT,heG u hu hT,integrable_fieldLink_of_bound hN hw hm hF hpF hbF u hT,
          integrable_fieldLink_of_bound hN hw hm hG hpG hbG u hT] with ω ef eg hf hg
        change F u (N ω) - G u (N ω) = _
        rw [ef,eg,add_sub_add_left_eq_sub]
        have e : fieldLink w 0 u H = fun z m => fieldLink w 0 u F z m - fieldLink w 0 u G z m := by
          funext z m
          exact mul_sub _ _ _
        rw [e,compInt_sub hf.1 hg.1 hf.2 hg.2]
      have hE := lintegral_fieldLink_le (N := N) (P := P) (α := α) hw 0 u hH zero_lt_one
      simp only [ENNReal.rpow_one,hm] at hE
      calc
        D u = ∫⁻ ω, ‖compInt (fieldLink w 0 u H) (intensity d α) (N ω)‖ₑ ∂P :=
          lintegral_congr_ae (he.mono fun ω h => congrArg (‖·‖ₑ) h)
        _ ≤ _ := (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
          (measurable_fieldLink hw 0 u hH) (by simp) (isPredictableFun_fieldLink w 0 u hpH)).trans
          ((mul_le_mul' le_rfl hE).trans_eq (by
            rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
            norm_num [D,mul_assoc]))
  filter_upwards [(lintegral_eq_zero_iff (mH q).eNorm).mp hD] with ω h
  exact sub_eq_zero.mp (eNorm_eq_zero.mp h)

end StablePAM
