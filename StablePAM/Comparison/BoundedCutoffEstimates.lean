import StablePAM.Moments.CriticalRate
import StablePAM.Comparison.CutoffMEstimate
import StablePAM.Comparison.ComparisonRateScales

/-! Finite-budget cutoff estimates from manuscript Lemmas 5.13(i) and 5.14. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace StablePAM.SectionFour

variable {d : ℕ} {α p T L : ℝ}

/-- Lemma 5.13(i). The constant is uniform over the noise, both cutoffs and all
endpoints through T. The right side retains the actual large-mark moment. -/
theorem critical_field_centered_bounded (hα : 1<α) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (hT : 0≤T) (hL : 0≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β a b : ℝ}, 0<β → β≤1 → 0<a → a≤1 → 1≤b → α*β^α*log b≤L →
      ∀ y : ℝ × (Fin d → ℝ), 0≤y.1 → y.1≤T →
      eLpNorm (fun ω => (cutoffSol α β a b (N ω) y).toReal-1) (ENNReal.ofReal α) P ≤
        ENNReal.ofReal (C*(β+(α*β^α*log b)^(1/α))) := by
  let D := 4*exp (rate218 d (p-1) (α-1) (α/(p-α)) L*T)
  let C := max (criticalRateConstant d α p T) (D^(1/α)+1)
  have hD : 0<D := by dsimp [D]; positivity
  have hα0 := zero_lt_one.trans hα
  have hC : 0<C := (by positivity : 0<D^(1/α)+1).trans_le (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N _ hN β a b hβ hβ1 ha ha1 hb hm y hy ht
  let m := α*β^α*log b
  have hm0 : 0≤m := mul_nonneg (mul_nonneg hα0.le (rpow_nonneg hβ.le _)) (log_nonneg hb)
  by_cases hsmall : m≤1
  · exact (critical_field_centered_explicit hN hα hp hp2 hd T hT hβ hβ1 ha ha1 hb hsmall y hy ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg hβ.le (rpow_nonneg hm0 _))))
  let U := fun ω => (cutoffSol α β a b (N ω) y).toReal
  have hU : Measurable U := ((measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    ((measurable_const (a := y)).prodMk measurable_id)).ennreal_toReal
  have hUnorm : eLpNorm U (ENNReal.ofReal α) P ≤ ENNReal.ofReal (D^(1/α)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
      hU.aestronglyMeasurable,ENNReal.toReal_ofReal hα0.le,← ENNReal.ofReal_rpow_of_nonneg hD.le (one_div_pos.mpr hα0).le]
    apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hα0).le
    apply (lintegral_mono (g := fun ω => cutoffSol α β a b (N ω) y^α) (fun ω => ?_)).trans
      (critical_field_uniform_bounded hN hα hβ.le hβ1 ha ha1 hb hp hp2 hd hL hm y hy ht)
    exact ENNReal.rpow_le_rpow (by rw [Real.eNorm_eq_ofReal (show 0≤U ω from ENNReal.toReal_nonneg)]; exact ENNReal.ofReal_toReal_le) hα0.le
  have h1 : eLpNorm (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal α) P = 1 := by
    simp [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top]
  have hsum : 1≤β+m^(1/α) := (Real.one_le_rpow (le_of_not_ge hsmall) (one_div_pos.mpr hα0).le).trans
    (le_add_of_nonneg_left hβ.le)
  calc
    _ ≤ eLpNorm U (ENNReal.ofReal α) P + eLpNorm (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal α) P :=
      eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hα.le)
    _ ≤ ENNReal.ofReal (D^(1/α)+1) := by rw [h1,ENNReal.ofReal_add (rpow_nonneg hD.le _) zero_le_one,ENNReal.ofReal_one]; gcongr
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_max_right ..).trans (le_mul_of_one_le_right hC.le hsum))

/-- The two field estimates in (4.2) under the finite mark budget. The same
constant bounds the raw moment and the normalized centered moment. -/
theorem cutoff_field_moments_bounded (hα : 1<α) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (hT : 0≤T) (hL : 0≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β a b : ℝ}, 0<β → β≤1 → 0<a → a≤1 → 1≤b → α*β^α*log b≤L →
      ∀ y : ℝ × (Fin d → ℝ), 0≤y.1 → y.1≤T →
      (∫⁻ ω,cutoffSol α β a b (N ω) y^α ∂P) ≤ ENNReal.ofReal C ∧
      (∫⁻ ω,‖(cutoffSol α β a b (N ω) y).toReal-1‖ₑ^α ∂P) ≤ ENNReal.ofReal (C*β^α*(1+log b)) := by
  obtain ⟨K,hK,H⟩ := critical_field_centered_bounded hα hp hp2 hd hT hL
  let D := 4*exp (rate218 d (p-1) (α-1) (α/(p-α)) L*T)
  let A := K^α * (2:ℝ)^(α-1)
  let C := max D (A*α)
  have hα0 := zero_lt_one.trans hα
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨C,(by positivity : 0<D).trans_le (le_max_left ..),?_⟩
  intro Ω _ P _ N _ hN β a b hβ hβ1 ha ha1 hb hm y hy ht
  refine ⟨(critical_field_uniform_bounded hN hα hβ.le hβ1 ha ha1 hb hp hp2 hd hL hm y hy ht).trans
    (ENNReal.ofReal_le_ofReal (le_max_left ..)),?_⟩
  let m := α*β^α*log b
  have hm0 : 0≤m := mul_nonneg (mul_nonneg hα0.le (rpow_nonneg hβ.le _)) (log_nonneg hb)
  have h := H hN hβ hβ1 ha ha1 hb hm y hy ht
  have hf := ((measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    ((measurable_const (a := y)).prodMk measurable_id)).ennreal_toReal.sub (measurable_const (a := (1:ℝ)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
    (show AEStronglyMeasurable (fun ω => (cutoffSol α β a b (N ω) y).toReal-1) P from hf.aestronglyMeasurable),
    ENNReal.toReal_ofReal hα0.le] at h
  have hpow := ENNReal.rpow_le_rpow h hα0.le
  change _ ≤ ENNReal.ofReal (K*(β+m^(1/α)))^α at hpow
  rw [← ENNReal.rpow_mul,one_div_mul_cancel hα0.ne',ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le (add_nonneg hβ.le (rpow_nonneg hm0 _))) hα0.le,
    Real.mul_rpow hK.le (add_nonneg hβ.le (rpow_nonneg hm0 _))] at hpow
  have hsum : (β+m^(1/α))^α ≤ (2:ℝ)^(α-1)*(β^α+m) := by
    let x : ℝ≥0 := ⟨β,hβ.le⟩
    let z : ℝ≥0 := ⟨m^(1/α),rpow_nonneg hm0 _⟩
    have hs : (β+m^(1/α))^α ≤ (2:ℝ)^(α-1)*(β^α+(m^(1/α))^α) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x z hα.le
    rwa [← Real.rpow_mul hm0,one_div_mul_cancel hα0.ne',Real.rpow_one] at hs
  apply hpow.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ A*(β^α+m) := (mul_le_mul_of_nonneg_left hsum (rpow_nonneg hK.le _)).trans_eq (mul_assoc _ _ _).symm
    _ ≤ (A*α)*β^α*(1+log b) := by
      have h₁ := mul_nonneg (mul_nonneg hA (rpow_nonneg hβ.le α)) (sub_nonneg.mpr hα.le)
      dsimp only [m]; linarith only [h₁]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (rpow_nonneg hβ.le _))
      (add_nonneg zero_le_one (log_nonneg hb))

/-- The spatial budget and the critical mark moment differ by the constant
α ĉ* for the manuscript's upper cutoff. -/
theorem comparisonCutoff_mark_moment {β R : ℝ} (hR : 0<R) :
    α*β^α*log (comparisonCutoff d α R) = (α*comparisonCutoffExponent d α)*comparisonRate α β R := by
  rw [comparisonCutoff,log_rpow hR,comparisonRate]; ring

/-- Both parts of (4.2) at the manuscript cutoff when β^α log R ≤ L.
The auxiliary exponent is chosen from the admissible range. -/
theorem comparisonCutoff_field_moments {t : ℝ} (hα : 1<α) (hα2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0≤t) (hL : 0≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β a R : ℝ}, 0<β → β≤1 → 0<a → a≤1 → 1≤R → comparisonRate α β R≤L →
      ∀ y : ℝ × (Fin d → ℝ), 0≤y.1 → y.1≤t →
      let b := comparisonCutoff d α R
      (∫⁻ ω,cutoffSol α β a b (N ω) y^α ∂P) ≤ ENNReal.ofReal C ∧
      (∫⁻ ω,‖(cutoffSol α β a b (N ω) y).toReal-1‖ₑ^α ∂P) ≤ ENNReal.ofReal (C*β^α*(1+log b)) := by
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec hα2 hd
  have hfac := mul_nonneg (zero_lt_one.trans hα).le (comparisonCutoffExponent_pos (d := d) hα).le
  obtain ⟨C,hC,H⟩ := cutoff_field_moments_bounded hα hp hp2 hpd ht (mul_nonneg hfac hL)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N _ hN β a R hβ hβ1 ha ha1 hR hm y hy hyt
  apply H hN hβ hβ1 ha ha1 (comparisonCutoff_ge_one hα hR) _ y hy hyt
  rw [comparisonCutoff_mark_moment (zero_lt_one.trans_le hR)]
  exact mul_le_mul_of_nonneg_left hm hfac

/-- Lemma 5.14 at the manuscript cutoff. One constant works on the whole time
interval, including the terminal time, for every radius R ≥ 1. -/
theorem compensatedM_comparisonCutoff_uniform_Lq {t q : ℝ} (hα : 1<α) (hα2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hq : 1<q) (hqa : q<α) (hL : 0≤L) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R a s : ℝ}, 0<β → β≤1 → 1≤R → 0<a → a≤1 →
      comparisonRate α β R≤L → 0≤s → s≤t → ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N],
      SatisfiesMecke N P (intensity d α) →
      eLpNorm (fun ω => compensatedM α β a (comparisonCutoff d α R) R t s (N ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal C := by
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec hα2 hd
  have hfac := mul_nonneg (zero_lt_one.trans hα).le (comparisonCutoffExponent_pos (d := d) hα).le
  obtain ⟨C,hC,H⟩ := compensatedM_uniform_Lq_bounded hα hp hp2 hpd hq hqa ht (mul_nonneg hfac hL)
  refine ⟨C,hC,?_⟩
  intro β R a s hβ hβ1 hR ha ha1 hm hs hst Ω _ P _ N _ hN
  have hR0 := zero_lt_one.trans_le hR
  apply H hβ hβ1 hR0 ha ha1 (comparisonCutoff_ge_one hα hR) _ hs hst hN
  rw [comparisonCutoff_mark_moment hR0]
  exact mul_le_mul_of_nonneg_left hm hfac

/-- The uniform first absolute moment of the actual stopped martingale follows
on the same budget, including s = 0 and s = t. -/
theorem compensatedM_comparisonCutoff_uniform_first_moment {t : ℝ} (hα : 1<α) (hα2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hL : 0≤L) :
    ∃ C : ℝ, 0≤C ∧ ∀ {β R a s : ℝ}, 0<β → β≤1 → 1≤R → 0<a → a≤1 →
      comparisonRate α β R≤L → 0≤s → s≤t → ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N],
      SatisfiesMecke N P (intensity d α) →
      (∫ ω, |compensatedM α β a (comparisonCutoff d α R) R t s (N ω)| ∂P) ≤ C := by
  let q := (1+α)/2
  have hq : 1<q := by dsimp [q]; linarith
  have hqa : q<α := by dsimp [q]; linarith
  obtain ⟨C,hC,H⟩ := compensatedM_comparisonCutoff_uniform_Lq hα hα2 hd ht hq hqa hL
  refine ⟨C,hC,?_⟩
  intro β R a s hβ hβ1 hR ha ha1 hm hs hst Ω _ P _ N _ hN
  let M := fun ω => compensatedM α β a (comparisonCutoff d α R) R t s (N ω)
  have hmeas : Measurable M := measurable_compensatedM
  have hnorm : eLpNorm M 1 P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hq.le : 1≤ENNReal.ofReal q)).trans
      (H hβ hβ1 hR ha ha1 hm hs hst hN)
  have hint := memLp_one_iff_integrable.mp (show MemLp M 1 P from
    hnorm.trans_lt ENNReal.ofReal_lt_top)
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  change ENNReal.ofReal (∫ ω,‖M ω‖ ∂P) ≤ _
  rw [ofReal_integral_norm_eq_lintegral_eNorm hint,← eLpNorm_one_eq_lintegral_eNorm hmeas.aestronglyMeasurable]
  exact hnorm

end StablePAM.SectionFour
