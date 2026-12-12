import StablePAM.Moments.CenteredMoments
import StablePAM.Moments.HeatMomentConvolution

/-! Small-mark estimates on finite time horizons for the flat field and the
point-source kernel. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b p T l : ℝ}
  {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}

/-- The constant in the compensated Poisson p-moment inequality. -/
noncomputable def poissonMomentCost (p : ℝ) := p*(2^p/(2-p)+2^(p+1)/(p-1))

private lemma mark_le (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hp : α < p) :
    (∫⁻ z, weight β a b z ^ p ∂levyMeasure α) ≤ ENNReal.ofReal (α/(p-α)*β^p*b^(p-α)) := by
  apply (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha hp).trans_eq
  congr 1
  ring

private lemma mark_unit_le (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 ≤ a) (hp : α < p) :
    (∫⁻ z, weight β a 1 z ^ p ∂levyMeasure α) ≤ ENNReal.ofReal (α/(p-α)) := by
  apply (mark_le (b := 1) hα hβ ha hp).trans
  simp only [Real.one_rpow,mul_one]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le)
    (Real.rpow_le_one hβ hβ1 (zero_lt_one.trans (hα.trans hp)).le)

private lemma centered_from_envelope (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1) (hp : α < p) (hp2 : p < 2)
    (hg : IsHarmonic heat volume l g) (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) (hf : g q ≠ ∞)
    (rate : ℝ) (hraw : ∀ u : ℝ × (Fin d → ℝ), l ≤ u.1 → u.1 ≤ q.1 →
      ∫⁻ ω, sol heat (weight β a 1) l g (mass α β a 1) (N ω) u ^ p ∂P ≤ heatMomentEnvelope l rate p g u)
    (hc : (∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p * heatMomentEnvelope l rate p g (s,y)) ≤
      ENNReal.ofReal (heatMomentCost d p rate) * heatMomentEnvelope l rate p g q) :
    (∫⁻ ω, ‖(sol heat (weight β a 1) l g (mass α β a 1) (N ω) q).toReal - (g q).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) * ENNReal.ofReal (α/(p-α)*β^p) *
        (ENNReal.ofReal (heatMomentCost d p rate) * heatMomentEnvelope l rate p g q) := by
  have hb := lintegral_centered_profile_rpow_le hN (measurable_weight β a 1) hg
    (mass_nonneg hα hβ ha ha1) (lintegral_weight hα hβ ha ha1) (hα.trans hp) hp2 q hq hf
  have hk := mark_le (b := 1) hα hβ ha.le hp
  simp only [Real.one_rpow,mul_one] at hk
  apply hb.trans
  refine mul_le_mul' (mul_le_mul' le_rfl hk) (le_trans ?_ hc)
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  exact lintegral_mono fun y => mul_le_mul' le_rfl (hraw (s,y) hs.1.le hs.2.le)

/-- The first inequality of Lemma 2.3 in p-th moment form, uniformly over
positive lower cutoffs and endpoints, with time dependence through t-s. -/
theorem small_kernel_centered (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hp : α < p) (hp2 : p < 2)
    (hd : (d:ℝ)*(p-1)/2 < 1) (v : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : l ≤ q.1) :
    let rate := momentRate d (p-1) (4*(α/(p-α)))
    (∫⁻ ω, ‖(cutoffKernel α β a 1 (N ω) l v q).toReal - (heat (q.1-l) q.2 v).toReal‖ₑ^p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) * ENNReal.ofReal (α/(p-α)*β^p) *
        (ENNReal.ofReal (heatMomentCost d p rate) * heatMomentEnvelope l rate p (kprof heat l v) q) := by
  let K := α/(p-α)
  have hK : 0 ≤ K := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le
  apply centered_from_envelope hN hα hβ ha ha1 hp hp2 (isHarmonic_heat l v) q hq ENNReal.ofReal_ne_top
  · intro u hu _
    have he := lintegral_solK_heat_rpow_le (meckeAfter_of_satisfiesMecke hN l) (measurable_weight β a 1)
      (mass_nonneg hα hβ ha ha1) (lintegral_weight hα hβ ha ha1) (θ := p-1) (by linarith)
      (by linarith) hd hK (by simpa only [show 1+(p-1)=p by ring] using mark_unit_le hα hβ hβ1 ha.le hp)
      v u hu
    simp only [show 1+(p-1)=p by ring,measure_univ,one_mul] at he
    exact he
  · exact kernel_heatMomentConvolution (hα.trans hp) hd (momentRate_pos (by positivity : 0 ≤ 4*K) hd) l v q

/-- The first inequality of Lemma 2.2 in p-th moment form for flat initial data. -/
theorem small_field_centered (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hp : α < p) (hp2 : p < 2)
    (hd : (d:ℝ)*(p-1)/2 < 1) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    let rate := momentRate d (p-1) (α/(p-α))
    (∫⁻ ω, ‖(cutoffSol α β a 1 (N ω) q).toReal - 1‖ₑ^p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p) * ENNReal.ofReal (α/(p-α)*β^p) *
        (ENNReal.ofReal (heatMomentCost d p rate) * heatMomentEnvelope 0 rate p (fun _ => 1) q) := by
  have hK : 0 ≤ α/(p-α) := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le
  have h := centered_from_envelope hN hα hβ ha ha1 hp hp2 (isHarmonic_one 0) q hq ENNReal.one_ne_top
    (momentRate d (p-1) (α/(p-α))) ?_ (flat_heatMomentConvolution (hα.trans hp) hd (momentRate_pos hK hd) q)
  · simpa only [ENNReal.toReal_one,cutoffSol] using h
  · intro u hu _
    have he := lintegral_sol_heat_rpow_le hN (measurable_weight β a 1) (mass_nonneg hα hβ ha ha1)
      (lintegral_weight hα hβ ha ha1) (θ := p-1) (by linarith) (by linarith) hd hK
      (by simpa only [show 1+(p-1)=p by ring] using mark_unit_le hα hβ hβ1 ha.le hp) u hu
    simpa only [heatMomentEnvelope,ENNReal.one_rpow,mul_one,sub_zero,show 1+(p-1)=p by ring] using he

end StablePAM
