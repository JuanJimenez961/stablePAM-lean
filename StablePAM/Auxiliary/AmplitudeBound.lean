import StablePAM.Solution.CompensatedExt
import StablePAM.Solution.Stationary

/-! A unit-amplitude split for a finite band of stable marks. It gives a uniform first
absolute moment when the space-time α-moment of the field is bounded uniformly. -/
open MeasureTheory ProbabilityTheory Real ENNReal Set Function
namespace StablePAM.SectionFour

noncomputable def bandMark (a b f z : ℝ) : ℝ := (Ioc a b).indicator (fun z => f*z) z

private lemma band_bound {α p a b f : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hα : 1 < α) (hp : α < p) :
    (∫⁻ z, ‖if |bandMark a b f z| ≤ 1 then bandMark a b f z else 0‖ₑ ^ p ∂levyMeasure α) ≤
      ENNReal.ofReal (α / (p-α)) * ENNReal.ofReal (f ^ α) ∧
    (∫⁻ z, ‖if |bandMark a b f z| ≤ 1 then 0 else bandMark a b f z‖ₑ ∂levyMeasure α) ≤
      ENNReal.ofReal (α / (α-1)) * ENNReal.ofReal (f ^ α) := by
  have hα0 := zero_lt_one.trans hα
  have hp0 := hα0.trans hp
  rcases hf.eq_or_lt with rfl | hf
  · simp [bandMark, ENNReal.zero_rpow_of_pos hp0]
  have hpos := one_div_pos.mpr hf
  have low (z : ℝ) : ‖if |bandMark a b f z| ≤ 1 then bandMark a b f z else 0‖ₑ ≤ weight f 0 (1/f) z := by
    by_cases hz : z ∈ Ioc a b
    · have hz0 := ha.trans_lt hz.1
      simp only [bandMark, indicator_of_mem hz, abs_of_nonneg (mul_nonneg hf.le hz0.le)]
      by_cases h : f*z ≤ 1
      · have hm : z ∈ Ioc 0 (1/f) := ⟨hz0, (le_div_iff₀ hf).mpr (by simpa [mul_comm] using h)⟩
        rw [ite_eq_left h, weight, indicator_of_mem hm, Real.eNorm_eq_ofReal (mul_nonneg hf.le hz0.le)]
      · simp [h]
    · simp [bandMark, indicator_of_notMem hz]
  have high (z : ℝ) : ‖if |bandMark a b f z| ≤ 1 then 0 else bandMark a b f z‖ₑ ≤ weightTop f (1/f) z := by
    by_cases hz : z ∈ Ioc a b
    · have hz0 := ha.trans_lt hz.1
      simp only [bandMark, indicator_of_mem hz, abs_of_nonneg (mul_nonneg hf.le hz0.le)]
      by_cases h : f*z ≤ 1
      · simp [h]
      · have hm : z ∈ Ioi (1/f) := by change 1/f < z; apply (div_lt_iff₀ hf).mpr; linarith [mul_comm f z]
        rw [ite_eq_right h, weightTop, indicator_of_mem hm, Real.eNorm_eq_ofReal (mul_nonneg hf.le hz0.le)]
    · simp [bandMark, indicator_of_notMem hz]
  have he (q : ℝ) : f ^ q * (1/f) ^ (q-α) = f ^ α := by
    rw [one_div, Real.inv_rpow hf.le, ← Real.rpow_neg hf.le, ← Real.rpow_add hf]
    congr 1
    ring
  constructor
  · apply (lintegral_mono (fun z => ENNReal.rpow_le_rpow (low z) hp0.le)).trans
    apply (lintegral_weight_rpow_le hα0.le hf.le le_rfl hp).trans
    rw [← ENNReal.ofReal_mul (div_nonneg hα0.le (sub_nonneg.mpr hp.le))]
    exact le_of_eq (congrArg ENNReal.ofReal (by rw [← he p]; ring))
  · apply (lintegral_mono high).trans
    rw [lintegral_weightTop hα hf.le hpos, massTop,
      ← ENNReal.ofReal_mul (div_nonneg hα0.le (sub_nonneg.mpr hα.le))]
    have h := he 1
    rw [Real.rpow_one] at h
    exact le_of_eq (congrArg ENNReal.ofReal (by rw [← h]; ring))

/-- Integrate any one-mark estimate first in the mark coordinate, then in space-time
and probability. -/
theorem lift_mark_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {α : ℝ} {h : Ω → Atom (Fin d → ℝ) → ℝ≥0∞} {v : Ω → ℝ → (Fin d → ℝ) → ℝ≥0∞}
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hh : ∀ ω, Measurable (h ω))
    (hb : ∀ ω r x, ∫⁻ z, h ω (r,x,z) ∂levyMeasure α ≤ C * v ω r x) :
    ∫⁻ ω, ∫⁻ u, h ω u ∂intensity d α ∂P ≤ C * ∫⁻ ω, (∫⁻ r, ∫⁻ x, v ω r x) ∂P := by
  rw [← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [intensity, lintegral_prod _ (hh ω).aemeasurable, ← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro r
  dsimp only
  rw [lintegral_prod (fun y => h ω (r,y)) ((hh ω).comp (measurable_const.prodMk measurable_id)).aemeasurable,
    ← lintegral_const_mul' _ _ hC]
  exact lintegral_mono (hb ω r)

/-- For a nonnegative predictable amplitude F and a finite positive mark band, split at
Fz = 1. The small part uses the project's compensated Lᵖ inequality, with α < p < 2.
All constants are independent of both band endpoints. -/
theorem unit_amplitude_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α p a b : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (ha : 0 ≤ a)
    (F : (ℝ × (Fin d → ℝ)) → Measure (Atom (Fin d → ℝ)) → ℝ)
    (hF : Measurable (uncurry F)) (hF0 : ∀ q n, 0 ≤ F q n)
    (hPred : ∀ q x n, q.1 ≤ x.1 → F q (n + Measure.dirac x) = F q n)
    (hint : ∫⁻ ω, ∫⁻ z, ‖bandMark a b (F (z.1,z.2.1) (N ω)) z.2.2‖ₑ ∂intensity d α ∂P ≠ ∞) :
    let G := fun (z : Atom (Fin d → ℝ)) n => bandMark a b (F (z.1,z.2.1) n) z.2.2
    let V := ∫⁻ ω, (∫⁻ r : ℝ, ∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((F (r,x) (N ω)) ^ α)) ∂P
    ∫⁻ ω, ‖compInt G (intensity d α) (N ω)‖ₑ ∂P ≤ 1 +
      ENNReal.ofReal (p * (2 ^ p / (2-p) + 2 ^ (p+1)/(p-1))) * (ENNReal.ofReal (α/(p-α)) * V) +
      2 * (ENNReal.ofReal (α/(α-1)) * V) := by
  let G := fun (z : Atom (Fin d → ℝ)) n => bandMark a b (F (z.1,z.2.1) n) z.2.2
  have hm : Measurable (uncurry G) := by
    classical
    have he : uncurry G = (fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) => if u.1.2.2 ∈ Ioc a b then F (u.1.1,u.1.2.1) u.2 * u.1.2.2 else 0) := by
      funext u; by_cases h : u.1.2.2 ∈ Ioc a b <;> simp [uncurry,G,bandMark,h]
    rw [he]
    exact Measurable.ite (measurableSet_Ioc.preimage (by fun_prop)) ((hF.comp
      (by fun_prop : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
        ((u.1.1,u.1.2.1),u.2))).mul (by fun_prop)) measurable_const
  have hpr : IsPredictableFun G := fun z x n hx => by dsimp only [G]; rw [hPred _ _ _ hx]
  have hM := meckeOn_of_satisfiesMecke hN (univ : Set (Atom (Fin d → ℝ)))
  let L := lowPart G 1
  let H := highPart G 1
  have hL := measurable_lowPart hm 1
  have hH := measurable_highPart hm 1
  have hl (z n) : ‖L z n‖ₑ ≤ ‖G z n‖ₑ := by dsimp [L,lowPart]; split_ifs <;> simp
  have hh (z n) : ‖H z n‖ₑ ≤ ‖G z n‖ₑ := by dsimp [H,highPart]; split_ifs <;> simp
  have hlint := ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun z => hl z (N ω))
  have hhint := ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun z => hh z (N ω))
  have hlmom := lintegral_compInt_rpow_le_of_sigmaFinite hM MeasurableSet.univ hL
    (by simp) (isPredictableFun_lowPart hpr 1) hlint (hα.trans hp) hp2
  have hhmom := lintegral_compInt_le hM hH (by simp) (isPredictableFun_highPart hpr 1)
  have hlA := ae_integrable_of_mecke hM hL (by simp) (isPredictableFun_lowPart hpr 1) hlint
  have hhA := ae_integrable_of_mecke hM hH (by simp) (isPredictableFun_highPart hpr 1) hhint
  have hsum (z n) : L z n + H z n = G z n := by dsimp [L,H,lowPart,highPart]; split_ifs <;> simp
  have hpt : ∀ᵐ ω ∂P, ‖compInt G (intensity d α) (N ω)‖ₑ ≤
      (1 + ‖compInt L (intensity d α) (N ω)‖ₑ ^ p) + ‖compInt H (intensity d α) (N ω)‖ₑ := by
    filter_upwards [hlA, hhA] with ω h₁ h₂
    have he := compInt_add (G₁ := L) (G₂ := H) h₁.1 h₂.1 h₁.2 h₂.2
    simp_rw [hsum] at he
    rw [he]
    apply (eNorm_add_le ..).trans
    apply add_le_add_left
    by_cases hx : ‖compInt L (intensity d α) (N ω)‖ₑ ≤ 1
    · exact hx.trans le_self_add
    · exact (by simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (hα.trans hp).le : ‖compInt L (intensity d α) (N ω)‖ₑ ≤ _).trans le_add_self
  have hLm := (measurable_compInt_kernel N (μ := intensity d α) hL).eNorm.pow_const p
  have hsplit := lintegral_mono_ae hpt
  rw [lintegral_add_left (f := fun ω => 1 + ‖compInt L (intensity d α) (N ω)‖ₑ ^ p) (measurable_const.add hLm), lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one] at hsplit
  have low := lift_mark_bound (P := P) (α := α) (C := ENNReal.ofReal (α/(p-α))) ENNReal.ofReal_ne_top
    (h := fun ω z => ‖L z (N ω)‖ₑ ^ p)
    (fun ω => ((hL.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const p))
    (fun ω r x => (band_bound (b := b) ha (hF0 (r,x) (N ω)) hα hp).1)
  have high := lift_mark_bound (P := P) (α := α) (C := ENNReal.ofReal (α/(α-1))) ENNReal.ofReal_ne_top
    (h := fun ω z => ‖H z (N ω)‖ₑ)
    (fun ω => (hH.comp (measurable_id.prodMk measurable_const)).eNorm)
    (fun ω r x => (band_bound (b := b) ha (hF0 (r,x) (N ω)) hα hp).2)
  exact hsplit.trans (add_le_add (add_le_add_right (hlmom.trans (mul_le_mul_right low _)) _)
    (hhmom.trans (mul_le_mul_right high _)))

end StablePAM.SectionFour
