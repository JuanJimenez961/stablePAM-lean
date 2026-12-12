import StablePAM.Comparison.ComparisonIntegral
import StablePAM.Comparison.ComparisonTime

/-! The full rate of the signed linear term in (4.11). -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour
attribute [local irreducible] cutoffSol compensatedM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t p : ℝ}

noncomputable def comparisonT2 (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β a b R t : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  α * comparisonIntegral P d α R t fun q ω => ((cutoffSol α β a b (N ω) q).toReal-1) *
      h q.1 (compensatedM α β a b R t q.1 (N ω))

private theorem markResponse_smoothing {α K τ R : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hR : 0 < R) :
    markResponseCost α (2 * (K * τ^(-(α-1)/α))) (K * τ^(-1:ℝ) * R^(-(d:ℝ)/α)) =
    ENNReal.ofReal ((α/((2-α)*(α-1)) * (2*K)^(2-α) * K^(α-1)) *
      R^(-(d:ℝ)*(α-1)/α) * τ^(-2*(α-1)/α)) := by
  have hα0 := zero_lt_one.trans hα
  have hA : 0 ≤ 2-α := by linarith
  have hB : 0 ≤ α-1 := by linarith
  have hc : 0 ≤ α/((2-α)*(α-1)) := by positivity
  unfold markResponseCost
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hA,ENNReal.ofReal_rpow_of_nonneg (by positivity) hB,
    ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_assoc 2 K,
     Real.mul_rpow (by positivity : 0 ≤ 2*K) (Real.rpow_nonneg hτ.le _),
     Real.mul_rpow (by positivity : 0 ≤ K*τ^(-1:ℝ)) (Real.rpow_nonneg hR.le _),
     Real.mul_rpow hK (Real.rpow_nonneg hτ.le _),
     ← Real.rpow_mul hR.le,← Real.rpow_mul hτ.le,← Real.rpow_mul hτ.le]
  have e : τ^((-(α-1)/α)*(2-α))*τ^((-1:ℝ)*(α-1)) = τ^(-2*(α-1)/α) := by
    rw [← Real.rpow_add hτ]
    congr 1
    field_simp; ring
  rw [← e,show (-(d:ℝ)/α)*(α-1) = -(d:ℝ)*(α-1)/α by ring]
  ring

theorem measurable_comparisonT2Test {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) :
    Measurable fun v : (ℝ × (Fin d → ℝ)) × Ω => ((cutoffSol α β a b (N v.2) v.1).toReal-1) *
      h v.1.1 (compensatedM α β a b R t v.1.1 (N v.2)) := by
  have hM := (measurable_compensatedM_time (α := α) (β := β) (a := a) (b := b) (R := R) (t := t) (N := N)).comp
    (by fun_prop : Measurable fun v : (ℝ × (Fin d → ℝ)) × Ω => (v.1.1,v.2))
  exact (measurable_cutoffSol.ennreal_toReal.sub measurable_const).mul
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk hM))

/-- Absolute integrability before applying covariance cancellation. -/
theorem comparisonT2_integrable (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) {g : ℝ → ℝ}
    (hh : ∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ g s) (hg : IntegrableOn g (Ioo 0 t)) :
    Integrable (fun v : (ℝ × (Fin d → ℝ)) × Ω => comparisonWeight d α R t v.1 *
      (((cutoffSol α β a b (N v.2) v.1).toReal-1) * h v.1.1 (compensatedM α β a b R t v.1.1 (N v.2))))
      (((volume.restrict (Ioo 0 t)).prod volume).prod P) := by
  let X := fun (q : ℝ × (Fin d → ℝ)) (ω : Ω) => ((cutoffSol α β a b (N ω) q).toReal-1) *
      h q.1 (compensatedM α β a b R t q.1 (N ω))
  apply comparison_integrable (X := X) hd hα.le hR (measurable_comparisonT2Test hm) (g := fun s => 2*g s) (by
    intro s hs y
    let U := fun ω => cutoffSol α β a b (N ω) (s,y)
    let B := g s
    have hu : Measurable U := measurable_cutoffSol.comp (measurable_const.prodMk measurable_id :
      Measurable fun ω : Ω => ((s,y),ω))
    have he (ω : Ω) : ‖X (s,y) ω‖ₑ ≤ (U ω+1)*ENNReal.ofReal B := by
      rw [show X (s,y) ω = ((U ω).toReal-1)*h s (compensatedM α β a b R t s (N ω)) from rfl,eNorm_mul]
      apply mul_le_mul'
      · apply eNorm_sub_le.trans
        simp only [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,eNorm_one]
        exact add_le_add ENNReal.ofReal_toReal_le le_rfl
      · rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hh s hs _)
    apply (lintegral_mono he).trans
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hu,
      show (∫⁻ ω, U ω ∂P) = 1 from lintegral_cutoffSol hN hα hβ ha hab hs.1.le y]
    simp only [lintegral_const,measure_univ,mul_one]
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    norm_num [B]) (hg.const_mul 2)

/-- (4.11) for every jointly measurable time-dependent test with the two smoothing bounds.
The constant precedes the cutoff, coupling, radius, test, and noise. -/
theorem comparisonT2_rate_bounded {d : ℕ} {α p t K Λ : ℝ} (hd : 1 ≤ d) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a b R : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b →
      α*β^α*Real.log b ≤ Λ → 0 < R → ∀ (h : ℝ → ℝ → ℝ), Measurable (uncurry h) →
      (∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ K*(t-s)^(-(α-1)/α)) →
      (∀ s ∈ Ioo 0 t, ∀ x z, |h s x-h s z| ≤ (K*(t-s)^(-1:ℝ))*|x-z|) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      |comparisonT2 N P α β a b R t h| ≤ C*β*R^(-(d:ℝ)*(α-1)/α) := by
  let e := -2*(α-1)/α
  let C₀ := t * (α/((2-α)*(α-1)) * (2*K)^(2-α) * K^(α-1)) * (2*criticalFieldCostBounded d α p t Λ)
  let C := α*(2:ℝ)^d*C₀*(t^(e+1)/(e+1))
  have hα0 := zero_lt_one.trans hα
  have hexp : -1 < e := by dsimp [e]; rw [lt_div_iff₀ hα0]; linarith
  have hexp' : -1 < -(α-1)/α := by rw [lt_div_iff₀ hα0]; linarith
  have hCf : 0 ≤ criticalFieldCostBounded d α p t Λ := by unfold criticalFieldCostBounded; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity [sub_pos.mpr (hp.trans hp2),sub_pos.mpr hα]
  have hval : 0 ≤ t^(e+1)/(e+1) := by positivity [show 0 < e+1 by linarith]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro β a b R hβ hβ1 ha ha1 hb hlog hR h hm hh hl Ω _ P _ N _ hN
  let X := fun (q : ℝ × (Fin d → ℝ)) (ω : Ω) => ((cutoffSol α β a b (N ω) q).toReal-1) *
      h q.1 (compensatedM α β a b R t q.1 (N ω))
  have hX : Measurable (uncurry X) := measurable_comparisonT2Test hm
  have hfinite := comparisonT2_integrable hN hd hα hβ.le ha (ha1.trans hb) hR hm hh
    ((integrableOn_time_rpow ht hexp').const_mul K)
  let A := C₀*β*R^(-(d:ℝ)*(α-1)/α)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpt (s : ℝ) (hs : s ∈ Ioo 0 t) (y : Fin d → ℝ) : ‖∫ ω, X (s,y) ω ∂P‖ₑ ≤
      ENNReal.ofReal (A*(t-s)^e) := by
    have hτ := sub_pos.mpr hs.2
    have H := cutoff_covariance_le_bounded hN hα hβ hβ1 ha ha1 hb hp hp2 hpd hΛ hlog hR hs.1.le hs.2.le y
      (h s) (hm.comp (measurable_const.prodMk measurable_id)) (hh s hs)
      (mul_nonneg hK (Real.rpow_nonneg hτ.le _)) (hl s hs)
    rw [markResponse_smoothing hα (hp.trans hp2) hK hτ hR] at H
    apply H.trans
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),
      ← ENNReal.ofReal_mul (by positivity [sub_pos.mpr (hp.trans hp2),sub_pos.mpr hα]),
      ← ENNReal.ofReal_mul hβ.le,← ENNReal.ofReal_mul hs.1.le]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right hs.2.le (by positivity [sub_pos.mpr (hp.trans hp2),sub_pos.mpr hα])).trans_eq
    dsimp [A,C₀,e]; ring
  have H := comparisonIntegral_enorm_le hd hα.le hR hX hfinite hpt
  have hI := (integrableOn_time_rpow ht hexp).const_mul A
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun s => A*(t-s)^e := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hn,integral_const_mul,integral_time_rpow ht hexp,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^d),Real.eNorm_eq_ofReal_abs] at H
  have H' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (2:ℝ)^d*(A*(t^(e+1)/(e+1))))).mp H
  change |α*comparisonIntegral P d α R t X| ≤ _
  rw [abs_mul,abs_of_pos hα0]
  exact (mul_le_mul_of_nonneg_left H' hα0.le).trans_eq (by dsimp [C,A]; ring)

/-- The signed linear comparison estimate on the unit budget. -/
theorem comparisonT2_rate {d : ℕ} {α p t K : ℝ} (hd : 1 ≤ d) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1) (ht : 0 < t) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a b R : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b →
      α*β^α*Real.log b ≤ 1 → 0 < R → ∀ (h : ℝ → ℝ → ℝ), Measurable (uncurry h) →
      (∀ s ∈ Ioo 0 t, ∀ x, |h s x| ≤ K*(t-s)^(-(α-1)/α)) →
      (∀ s ∈ Ioo 0 t, ∀ x z, |h s x-h s z| ≤ (K*(t-s)^(-1:ℝ))*|x-z|) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      |comparisonT2 N P α β a b R t h| ≤ C*β*R^(-(d:ℝ)*(α-1)/α) :=
  comparisonT2_rate_bounded hd hα hp hp2 hpd ht hK zero_le_one

end StablePAM.SectionFour
