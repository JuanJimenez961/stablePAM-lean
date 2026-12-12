import StablePAM.Comparison.ComparisonErrorEnvelope

/-! Small-mark cutoff error in (4.12). Its constant is uniform over a, β and the test. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal
namespace StablePAM.SectionFour
attribute [local irreducible] compensatedM cutoffSol comparisonKappa
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t p K : ℝ}

private theorem rate_mono_beta (ha : 1 < α) (hp : α < p) (hb : 0 < b)
    (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 < cutoffRate d α β b p ∧ cutoffRate d α β b p ≤ cutoffRate d α 1 b p := by
  have hα := (zero_lt_one.trans ha).le
  have H := Real.rpow_le_one hβ hβ1 (hα.trans hp.le)
  have hK : 0 ≤ α*β^p*b^(p-α)/(p-α) := by positivity [sub_pos.mpr hp]
  refine ⟨momentRate_pos hK hpd,?_⟩
  unfold cutoffRate momentRate
  rw [Real.one_rpow]
  have hΓ := (Real.Gamma_pos_of_pos (sub_pos.mpr hpd)).le
  apply Real.rpow_le_rpow (by positivity) _ (by positivity [sub_pos.mpr hpd])
  gcongr

private lemma uniform_field_power (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) {s : ℝ} (hs : s ∈ Ioo 0 t) (y : Fin d → ℝ) :
    (∫⁻ ω, ENNReal.ofReal ((cutoffSol α β a b (N ω) (s,y)).toReal^p) ∂P) ≤
      ENNReal.ofReal (2*Real.exp (cutoffRate d α 1 b p*t)) := by
  have h₁ := lintegral_cutoffSol_rpow_le hN hα hβ ha hab hp hp2 hpd hs.1.le y
  have hrate := rate_mono_beta hα hp (ha.trans_le hab) hpd hβ hβ1
  apply (le_trans _ h₁).trans
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    exact mul_le_mul hrate.2 hs.2.le hs.1.le (hrate.1.le.trans hrate.2)
  · apply lintegral_mono; intro ω
    dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_lt_one.trans (hα.trans hp)).le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans (hα.trans hp)).le

/-- Space-time envelope for the full absolute integral over (0,a]. -/
theorem small_mark_abs_envelope {d : ℕ} {α p t K b R : ℝ} (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) (hb : 0 < b) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a : ℝ}, 0 ≤ β → β ≤ 1 → 0 < a → a ≤ b →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Kernel Ω (Atom (Fin d → ℝ))) [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ v : ℝ → ℝ → ℝ, Measurable (uncurry v) → Measurable (uncurry fun s => deriv (v s)) →
      (∀ s ∈ Ioo 0 t, LipschitzWith 1 (v s)) → (∀ s ∈ Ioo 0 t, Differentiable ℝ (v s)) →
      (∀ s ∈ Ioo 0 t, LipschitzWith (K*(t-s)^(-1/α)).toNNReal (deriv (v s))) →
      (∫⁻ w, ‖markErrorIntegrand N α β a b R t v w‖ₑ
        ∂((P.prod ((volume.restrict (Ioo 0 t)).prod volume)).prod ((levyMeasure α).restrict (Ioc 0 a)))) ≤
        ENNReal.ofReal (C*a^(p-α)) := by
  let e := (-1/α)*(p-1)
  have he : -1 < e := by
    dsimp [e]; rw [div_mul_eq_mul_div,lt_div_iff₀ (zero_lt_one.trans hα)]; linarith
  let k := R^(-(d:ℝ)/α)
  let B := k^(p-1)*(k*(2*R)^d)
  let U := 2*Real.exp (cutoffRate d α 1 b p*t)
  let D := (K/2)^(p-1)*2^(2-p)*(α/(p-α))
  have hB : 0 ≤ B := by dsimp [B,k]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity [sub_pos.mpr hp,zero_lt_one.trans hα]
  refine ⟨D*U*B*(t^(e+1)/(e+1)),by positivity [show 0 < e+1 by linarith],?_⟩
  intro β a hβ hβ1 ha hab Ω hΩ P hP N hN hmecke v hv hvx hlip hd hL
  let A := D*a^(p-α)
  have hA : 0 ≤ A := mul_nonneg hD (Real.rpow_nonneg ha.le _)
  have point (s) (hs : s ∈ Ioo 0 t) (y : Fin d → ℝ) :
      (∫⁻ ω, ∫⁻ z in Ioc 0 a, ‖markErrorIntegrand N α β a b R t v ((ω,(s,y)),z)‖ₑ ∂levyMeasure α ∂P) ≤
      ENNReal.ofReal (A*(t-s)^e*U)*ENNReal.ofReal ((comparisonKappa d α R t (s,y))^p) := by
    let kq := comparisonKappa d α R t (s,y)
    let Y := fun ω => (cutoffSol α β a b (N ω) (s,y)).toReal
    have hkq : 0 ≤ kq := comparisonKappa_nonneg ..
    have hY (ω) : 0 ≤ Y ω := ENNReal.toReal_nonneg
    have hτ := sub_pos.mpr hs.2
    have hAτ : 0 ≤ A*(t-s)^e := mul_nonneg hA (Real.rpow_nonneg hτ.le _)
    let L := (K*(t-s)^(-1/α)).toNNReal
    have hLc : (L:ℝ) = K*(t-s)^(-1/α) := Real.coe_toNNReal _ (by positivity)
    have hscale : ((L:ℝ)/2)^(p-1)*2^(2-p)*(α/(p-α)*a^(p-α)) = A*(t-s)^e := by
      rw [hLc,show K*(t-s)^(-1/α)/2 = K/2*(t-s)^(-1/α) by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _),← Real.rpow_mul hτ.le]
      dsimp [A,D,e]; ring
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (A*(t-s)^e*kq^p) * ENNReal.ofReal ((Y ω)^p) ∂P := by
        apply lintegral_mono; intro ω
        simp only [Real.eNorm_eq_ofReal_abs]
        have H := (jumpRemainder_cutoff_bounds hα hp hp2.le ha hb (mul_nonneg hkq (hY ω))
          (hlip s hs) (hd s hs) (hL s hs) (compensatedM α β a b R t s (N ω))).1
        rw [← ENNReal.ofReal_mul (mul_nonneg hAτ (Real.rpow_nonneg hkq _))]
        apply H.trans_eq; congr 1
        rw [Real.mul_rpow hkq (hY ω),← hscale]; ring
      _ ≤ ENNReal.ofReal (A*(t-s)^e*kq^p) * ENNReal.ofReal U := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (uniform_field_power hmecke hα hp hp2 hpd hβ hβ1 ha hab hs y)
      _ = _ := by
        simp only [ENNReal.ofReal_mul (mul_nonneg hAτ (Real.rpow_nonneg hkq _)),
          ENNReal.ofReal_mul hAτ]
        ac_rfl
  let G := fun s => ENNReal.ofReal (A*(t-s)^e*U)*ENNReal.ofReal B
  have H := markErrorEnvelope hv hvx (Ioc 0 a) (H := G) (fun s hs =>
    (lintegral_mono (point s hs)).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (lintegral_comparisonKappa_power_le hR hs.2 (hα.trans hp).le)))
  apply H.trans_eq
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) : G s =
      ENNReal.ofReal (A*U*B) * ENNReal.ofReal ((t-s)^e) := by
    dsimp only [G]
    rw [← ENNReal.ofReal_mul (by positivity [sub_pos.mpr hs.2]),← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hg,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_time_rpow ht he)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => Real.rpow_nonneg (sub_pos.mpr hs.2).le _),
    integral_time_rpow ht he,← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [A]; ring

/-- The signed small-mark rate, including integrability before taking either outer integral. -/
theorem comparisonMarkError_small {d : ℕ} {α p t K b R : ℝ} (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) (hb : 0 < b) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a : ℝ}, 0 ≤ β → β ≤ 1 → 0 < a → a ≤ b →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Kernel Ω (Atom (Fin d → ℝ))) [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ v : ℝ → ℝ → ℝ, Measurable (uncurry v) → Measurable (uncurry fun s => deriv (v s)) →
      (∀ s ∈ Ioo 0 t, LipschitzWith 1 (v s)) → (∀ s ∈ Ioo 0 t, Differentiable ℝ (v s)) →
      (∀ s ∈ Ioo 0 t, LipschitzWith (K*(t-s)^(-1/α)).toNNReal (deriv (v s))) →
      Integrable (fun w : Ω × ErrorSpace d => ∫ z in Ioc 0 a,
        markErrorIntegrand N α β a b R t v (w,z) ∂levyMeasure α)
        (P.prod ((volume.restrict (Ioo 0 t)).prod volume)) ∧
      ‖comparisonMarkError N P α β a b R t (Ioc 0 a) v‖ₑ ≤ ENNReal.ofReal (C*a^(p-α)) := by
  obtain ⟨C,hC,H⟩ := small_mark_abs_envelope hα hp hp2 hpd ht hK hb hR
  refine ⟨C,hC,?_⟩
  intro β a hβ hβ1 ha hab Ω hΩ P hP N hN hmecke v hv hvx hlip hd hL
  exact (comparisonMarkError_of_envelope hv hvx _ ENNReal.ofReal_ne_top
    (H hβ hβ1 ha hab P N hmecke v hv hvx hlip hd hL)).2

end StablePAM.SectionFour
