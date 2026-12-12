import StablePAM.Comparison.ComparisonTransportRates
import StablePAM.Comparison.WassersteinWeak

/-! Sufficiency in the main convergence theorem and asymptotic comparability of the sharp rates. -/
open MeasureTheory ProbabilityTheory Filter ENNReal
open scoped Topology
namespace StablePAM.SectionFour

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t : ℝ}

noncomputable def fullWindowProbabilityLaw (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    [IsProbabilityMeasure P] (α β R t : ℝ) : ProbabilityMeasure ℝ := ⟨fullWindowLaw N P α β R t,inferInstance⟩

noncomputable def sharpBoxProbabilityLaw (d : ℕ) (α t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ProbabilityMeasure ℝ := ⟨sharpBoxLaw d α t μ,inferInstance⟩

/-- A bounded spatial budget forces the coupling below one along every family
of radii tending to infinity. -/
theorem eventually_coupling_le_one_of_tendsto {ι : Type*} {l : Filter ι} {R β : ι → ℝ}
    {α A : ℝ} (hα : 1 < α) (hr : Tendsto R l atTop)
    (hbound : ∀ᶠ i in l, comparisonRate α (β i) (R i) ≤ A) : ∀ᶠ i in l, β i ≤ 1 := by
  filter_upwards [hbound,hr.eventually_ge_atTop (Real.exp (max 1 A))] with i hb he
  have hR := (Real.exp_pos _).trans_le he
  have hl := (Real.le_log_iff_exp_le hR).mpr he
  have hl1 : 0 < Real.log (R i) := zero_lt_one.trans_le ((le_max_left _ _).trans hl)
  have hA := (le_max_right _ _).trans hl
  by_contra! H
  have H' := Real.one_lt_rpow H (zero_lt_one.trans hα)
  change β i^α*Real.log (R i) ≤ A at hb
  linarith only [hb,hA,mul_lt_mul_of_pos_right H' hl1]

theorem eventually_coupling_le_one {β : ℝ → ℝ} (hα : 1 < α) (hβ : ∀ᶠ R in atTop, 0 < β R)
    {A : ℝ} (hbound : ∀ᶠ R in atTop, comparisonRate α (β R) R ≤ A) : ∀ᶠ R in atTop, β R ≤ 1 :=
  eventually_coupling_le_one_of_tendsto hα tendsto_id hbound

/-- The quantitative upper estimate eventually holds for any positive coupling with vanishing
critical rate. No separate global boundedness assumption on the coupling is necessary. -/
theorem eventual_window_wasserstein_upper (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0<t)
    {β : ℝ → ℝ} (hβ : ∀ᶠ R in atTop, 0 < β R)
    (hrate : Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop,
      wassersteinOne (fullWindowLaw N P α (β R) R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
        ≤ ENNReal.ofReal (C*(comparisonRate α (β R) R + R⁻¹)) := by
  obtain ⟨_,C,c₀,R₀,_,hC,h₀,_,H⟩ := window_two_sided_wasserstein hd hα hα2 hda ht
  have hb := (hrate.eventually (gt_mem_nhds h₀)).mono fun _ h => h.le
  refine ⟨C,hC,?_⟩
  filter_upwards [hβ,hb,eventually_coupling_le_one hα hβ hb,eventually_ge_atTop R₀] with R hβr hbudget hβ1 hR
  exact (H hβr hβ1 hR hbudget hN).2

theorem window_wasserstein_tendsto_zero (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0<t)
    {β : ℝ → ℝ} (hβ : ∀ᶠ R in atTop, 0 < β R)
    (hrate : Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0)) :
    Tendsto (fun R => wassersteinOne (fullWindowLaw N P α (β R) R t)
      (sharpBoxLaw d α t (standardStableLaw α hα hα2))) atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := eventual_window_wasserstein_upper hN hd hα hα2 hda ht hβ hrate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ (Eventually.of_forall fun _ => zero_le) H
  simpa using ENNReal.tendsto_ofReal ((hrate.add tendsto_inv_atTop_zero).const_mul C)

/-- Sufficiency in the main theorem, with convergence in the topology of weak convergence
of probability measures on the real line. -/
theorem fullWindowLaw_tendsto_sharpBoxLaw (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0<t)
    {β : ℝ → ℝ} (hβ : ∀ᶠ R in atTop, 0 < β R)
    (hrate : Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0)) :
    Tendsto (fun R => fullWindowProbabilityLaw N P α (β R) R t) atTop
      (𝓝 (sharpBoxProbabilityLaw d α t (standardStableLaw α hα hα2))) := by
  apply tendsto_probabilityMeasure_of_wassersteinOne
  · exact hβ.mono fun _ hb => integrable_fullWindowLaw_id hN hα hα2 hda hb.le ht.le
  · exact integrable_sharpBoxLaw_id (integrable_id_of_standardStableLaw (isStandardStableLaw_standardStableLaw hα hα2) hα)
  · exact window_wasserstein_tendsto_zero hN hd hα hα2 hda ht hβ hrate

/-- The final assertion of the two-sided rate theorem. -/
theorem window_wasserstein_exact_order (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hα2 : α < 2) (hda : (d:ℝ)*(α-1)/2 < 1) (ht : 0<t)
    {β : ℝ → ℝ} (hβ : ∀ᶠ R in atTop, 0 < β R)
    (hrate : Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0))
    (hscale : Tendsto (fun R : ℝ => R^((1:ℝ)/2)*comparisonRate α (β R) R) atTop atTop) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R in atTop,
      let D := wassersteinOne (fullWindowLaw N P α (β R) R t) (sharpBoxLaw d α t (standardStableLaw α hα hα2))
      ENNReal.ofReal (c*comparisonRate α (β R) R) ≤ D ∧ D ≤ ENNReal.ofReal (C*comparisonRate α (β R) R) := by
  obtain ⟨c,C,c₀,R₀,hc,hC,h₀,_,H⟩ := window_two_sided_wasserstein hd hα hα2 hda ht
  have hb := (hrate.eventually (gt_mem_nhds h₀)).mono fun _ h => h.le
  refine ⟨c/2,2*C,by positivity,by positivity,?_⟩
  filter_upwards [hβ,hb,eventually_coupling_le_one hα hβ hb,eventually_ge_atTop R₀,eventually_ge_atTop (1:ℝ),
    (tendsto_atTop.mp hscale (max 1 (2*C/c)))] with R hβr hbudget hβ1 hR hR1 hlarge
  have hh := H hβr hβ1 hR hbudget hN
  have hRp := zero_lt_one.trans_le hR1
  let u := comparisonRate α (β R) R
  have hs : (max 1 (2*C/c))*R^(-(1:ℝ)/2) ≤ u := by
    have he := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hRp.le (-(1:ℝ)/2))
    convert he using 1
    change u = R^((1:ℝ)/2)*u*R^(-(1:ℝ)/2)
    rw [mul_right_comm,← Real.rpow_add hRp,show (1:ℝ)/2 + -1/2 = 0 by ring,Real.rpow_zero,one_mul]
  have h1 : R^(-(1:ℝ)/2) ≤ u := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_max_left 1 (2*C/c))
      (Real.rpow_nonneg hRp.le (-(1:ℝ)/2))).trans hs
  have h2 := (mul_le_mul_of_nonneg_right (le_max_right 1 (2*C/c)) (Real.rpow_nonneg hRp.le (-(1:ℝ)/2))).trans hs
  have hl : c/2*u ≤ c*u-C*R^(-(1:ℝ)/2) := by
    rw [div_mul_eq_mul_div] at h2
    have he := (div_le_iff₀ hc).mp h2
    linarith only [he]
  have hinv : R⁻¹ ≤ u := by
    apply le_trans _ h1
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hR1; norm_num
  exact ⟨(ENNReal.ofReal_le_ofReal hl).trans hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal (by
    change C*(u+R⁻¹) ≤ 2*C*u
    linarith only [mul_le_mul_of_nonneg_left hinv hC.le]))⟩

end StablePAM.SectionFour
