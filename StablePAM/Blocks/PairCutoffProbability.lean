import StablePAM.Blocks.PairCoefficientProbability
import StablePAM.Blocks.PairCoefficientFactors

/-! Applying the half-mean estimate to the actual small-noise coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem toReal_moment_norm {p D : ℝ} (hp : 0<p) (hD : 0≤D) {U : Ω → ℝ≥0∞}
    {m : ℝ≥0∞} (hm : Measurable U) (hfin : m≠∞) (hmean : ∫⁻ ω,U ω ∂P = m)
    (hmom : (∫⁻ ω,U ω^p ∂P) ≤ ENNReal.ofReal D*m^p) :
    MemLp (fun ω => (U ω).toReal) (ENNReal.ofReal p) P ∧
      (∫ ω,(U ω).toReal ∂P) = m.toReal ∧
      lpNorm (fun ω => (U ω).toReal) (ENNReal.ofReal p) P ≤ D^(1/p)*m.toReal := by
  have he : eLpNorm (fun ω => (U ω).toReal) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (D^(1/p))*m := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm.ennreal_toReal.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    have h : (∫⁻ ω, ‖(U ω).toReal‖ₑ^p ∂P) ≤ ENNReal.ofReal D*m^p := by
      refine (lintegral_mono fun ω => ?_).trans hmom
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le
    refine (ENNReal.rpow_le_rpow h (one_div_pos.mpr hp).le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le,← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
      ENNReal.rpow_one,ENNReal.ofReal_rpow_of_nonneg hD (one_div_pos.mpr hp).le]
  have hn := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal (D^(1/p))≠∞) hfin
  exact ⟨he.trans_lt hn.lt_top,
    (integral_toReal hm.aemeasurable (ae_lt_top hm (hmean.trans_ne hfin))).trans (congrArg ENNReal.toReal hmean),
    by simpa only [toReal_eLpNorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hD (1/p))]
      using ENNReal.toReal_mono hn he⟩

variable {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a t p D : ℝ}

/-- Lower bound for the actual finite-cutoff product from its three raw moment envelopes. -/
theorem pairCutoffCoefficient_probability_of_moments
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (hp : 1<p) (hβ : 0≤β)
    (hk : a ∈ Ioc (0:ℝ) 1) (B : Measure (Fin d → ℝ)) [SFinite B]
    (e v : Atom (Fin d → ℝ)) (he : 0≤e.1) (hev : e.1≤v.1) (hv : v.1≤t)
    (hb : 0≤D) (hK : 1 ≤ D^(1/p))
    (hfin : (∫⁻ x,heat (t-v.1) x v.2.1 ∂B) ≠ ∞)
    (hmom : ∀ i : Fin 3, (∫⁻ ω, (pairCoefficientFactor α β t a B e v (N ω) i)^p ∂P) ≤
      ENNReal.ofReal D * (![1,heat (v.1-e.1) v.2.1 e.2.1, ∫⁻ x,heat (t-v.1) x v.2.1 ∂B] i)^p)
    {b : ℝ} (hb0 : 0≤b) (hbc : b ≤ Real.exp (-(massTop α β 1*t))) :
    (2*D^(1/p))^(-3*p/(p-1)) ≤ P.real {ω | b * (heat (v.1-e.1) v.2.1 e.2.1).toReal *
      (∫⁻ x, heat (t-v.1) x v.2.1 ∂B).toReal / 8 ≤ (pairCutoffCoefficient α β a t B (N ω) e v).toReal} := by
  let U := fun (i : Fin 3) ω => pairCoefficientFactor α β t a B e v (N ω) i
  let m : Fin 3 → ℝ≥0∞ := ![1,heat (v.1-e.1) v.2.1 e.2.1,∫⁻ x,heat (t-v.1) x v.2.1 ∂B]
  have hm (i) : Measurable (U i) := measurable_pairCoefficientFactor N α β t a B e v i
  have hf (i) : m i ≠ ∞ := by
    fin_cases i
    · exact ENNReal.one_ne_top
    · exact ENNReal.ofReal_ne_top
    · exact hfin
  have hmean (i) : (∫⁻ ω,U i ω ∂P) = m i := by
    fin_cases i
    · exact lintegral_cutoffSol hN ha hβ hk.1 hk.2 he e.2.1
    · exact lintegral_cutoffKernel hN ha hβ hk.1 hk.2 hev v.2.1 e.2.1
    · change (∫⁻ ω, ∫⁻ x, cutoffKernel α β a 1 (N ω) v.1 v.2.1 (t,x) ∂B ∂P) = _
      have h := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := 1) v.1 v.2.1).comp
        (show Measurable fun z : Ω × (Fin d → ℝ) => ((t,z.2),z.1) from
          (measurable_const.prodMk measurable_snd).prodMk measurable_fst)
      rw [lintegral_lintegral_swap (f := fun ω x => cutoffKernel α β a 1 (N ω) v.1 v.2.1 (t,x)) h.aemeasurable]
      simp only [lintegral_cutoffKernel hN ha hβ hk.1 hk.2 hv]
      rfl
  have hbound i := toReal_moment_norm (zero_lt_one.trans hp) hb (hm i) (hf i) (hmean i) (hmom i)
  have hind := (iIndepFun_pairCoefficientFactors hN β t B e v hev).comp
    (fun _ f => (f a).toReal) (fun _ => (measurable_pi_apply a).ennreal_toReal)
  have H := probability_three_factor_lower_bound hp hK hb0 hbc (fun i ω => (U i ω).toReal) (fun i => (m i).toReal)
    hind (fun i => (hm i).ennreal_toReal) (fun i => ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (fun i => (hbound i).1) (fun i => (hbound i).2.1) (fun i => (hbound i).2.2)
  apply H.trans_eq
  congr 1
  ext ω
  simp [Fin.prod_univ_three,U,m,pairCoefficientFactor,pairCutoffCoefficient,ENNReal.toReal_mul,mul_assoc, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end StablePAM
