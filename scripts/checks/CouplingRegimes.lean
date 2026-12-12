import StablePAM.Main.ManuscriptMain

open MeasureTheory ProbabilityTheory Filter StablePAM StablePAM.SectionFour Set
open scoped Topology ENNReal

namespace Independent
noncomputable def coupling (k R : ℝ) := (Real.log R)^k

lemma coupling_bound {k : ℝ} (hk : k ≤ 0) :
    ∀ᶠ R in atTop, 0 < coupling k R ∧ coupling k R ≤ 1 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with R hR
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _,
    Real.rpow_le_one_of_one_le_of_nonpos hR hk⟩

lemma budget_formula (k : ℝ) :
    (fun R : ℝ => (coupling k R)^(3/2:ℝ)*Real.log R) =ᶠ[atTop]
      (fun R => (Real.log R)^(k*(3/2)+1)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with R hR
  simp [coupling, ← Real.rpow_mul hR.le, Real.rpow_add hR]

lemma subcritical : Tendsto (fun R => (coupling (-4/3) R)^(3/2:ℝ)*Real.log R) atTop (𝓝 0) := by
  apply Filter.Tendsto.congr' (budget_formula (-4/3)).symm
  norm_num
  simp only [Real.rpow_neg_one]
  apply Filter.Tendsto.congr _ (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  intro x
  rfl

lemma critical : ¬ Tendsto (fun R => (coupling (-2/3) R)^(3/2:ℝ)*Real.log R) atTop (𝓝 0) := by
  intro h
  have h' := h.congr' (budget_formula (-2/3))
  norm_num at h'

noncomputable abbrev X {Ω : Type*} [MeasurableSpace Ω]
    (N : Kernel Ω (Atom (Fin 2 → ℝ))) (β : ℝ → ℝ) (R : ℝ) (ω : Ω) : ℝ :=
  R^(-(2:ℝ)/(3/2))/β R * ∫ x, uStar (3/2) (β R) (N ω) (1,x)-1 ∂WindowFubini.boxMeasure 2 R

theorem three_regimes :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N : Kernel Ω (Atom (Fin 2 → ℝ))) (_ : IsProbabilityMeasure P) (_ : IsSFiniteKernel N),
      SatisfiesMecke N P (intensity 2 (3/2)) ∧ ∃ Zg Zc Zh : Ω → ℝ,
        IsDetStableIntegral N P (3/2) (rawCubeAmplitude 2 1 1) Zg ∧
        Zg =ᵐ[P] Zc ∧ Zg =ᵐ[P] Zh ∧
        TendstoInDistribution (X N (coupling (-4/3))) atTop Zg (fun _ => P) P ∧
        ¬ TendstoInDistribution (X N (coupling (-2/3))) atTop Zc (fun _ => P) P ∧
        ¬ TendstoInDistribution (X N (fun _ => 1)) atTop Zh (fun _ => P) P := by
  obtain ⟨Ω,m,P,N,hP,hS,hN⟩ := exists_poisson 2 (3/2)
  obtain ⟨Zg,hg,ig⟩ := spatial_average_stable_iff (t := 1) hN (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (coupling_bound (k := -4/3) (by norm_num))
  obtain ⟨Zc,hc,ic⟩ := spatial_average_stable_iff (t := 1) hN (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (coupling_bound (k := -2/3) (by norm_num))
  have hb : ∀ᶠ R : ℝ in atTop, 0 < (fun _ : ℝ => (1:ℝ)) R ∧ (fun _ : ℝ => (1:ℝ)) R ≤ 1 := by simp
  obtain ⟨Zh,hh,ih⟩ := spatial_average_stable_iff (t := 1) hN (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb
  refine ⟨Ω,m,P,N,hP,hS,hN,Zg,Zc,Zh,hg,hg.ae_unique hc,hg.ae_unique hh,ig.mpr subcritical,
    fun h => critical (ic.mp h),?_⟩
  intro h
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_log_atTop 0 (by simpa using ih.mp h)

theorem any_target_not_dirac {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {a t : ℝ}
    (hN : SatisfiesMecke N P (intensity d a)) (ha : 1<a) (ha2 : a<2) (ht : 0<t)
    {Z : Ω → ℝ} (hZ : IsDetStableIntegral N P a (rawCubeAmplitude d 1 t) Z) (c : ℝ) :
    P.map Z ≠ Measure.dirac c := by
  obtain ⟨_,Y,_,hY,_,law⟩ := exists_window_stable_integrals (isStandardStableLaw_standardStableLaw ha ha2) hN ha ha2 (R := 1) zero_lt_one ht
  have amp : sharpStableAmplitude d a 1 t = rawCubeAmplitude d 1 t := by
    rw [sharpStableAmplitude_eq_const_mul_rawCube]; simp
  rw [amp] at hY
  rw [Measure.map_congr (hZ.ae_unique hY), law]
  let s := (stableNormalization a * (2:ℝ)^d*t)^(1/a)
  have hs : 0 < s := Real.rpow_pos_of_pos (mul_pos (mul_pos (stableNormalization_pos ha ha2) (by positivity)) ht) _
  intro bad
  have e := congrArg (fun μ : Measure ℝ => ‖charFun μ 1‖) bad
  change ‖charFun ((standardStableLaw a ha ha2 : Measure ℝ).map (s * ·)) 1‖ = ‖charFun (Measure.dirac c) 1‖ at e
  rw [charFun_map_mul, mul_one, norm_charFun_standardStableLaw (isStandardStableLaw_standardStableLaw ha ha2),
      abs_of_pos hs, charFun_dirac, Complex.norm_exp] at e
  simp at e
  exact (Real.rpow_pos_of_pos hs a).ne' e

#print axioms three_regimes
#print axioms any_target_not_dirac
end Independent
