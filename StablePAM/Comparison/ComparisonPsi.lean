import StablePAM.Comparison.BoundedCutoffEstimates
import StablePAM.Comparison.RetainedMecke

/-! The centered critical-moment estimate for the nonlinear term ψ in (4.10). -/
open MeasureTheory ProbabilityTheory Set ENNReal
open scoped NNReal
namespace StablePAM.SectionFour
attribute [local irreducible] cutoffSol

theorem markPsi_nonneg {α x : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x) : 0 ≤ markPsi α x := by
  have h := one_add_mul_self_le_rpow_one_add (s := x-1) (by linarith) hα
  rw [show 1+(x-1)=x by ring] at h
  unfold markPsi; linarith

/-- The derivative of the convexity remainder is Hölder of order α−1 at one. -/
theorem markPsi_le_centered_rpow {α : ℝ} (hα : 1 < α) (hα2 : α < 2) {x : ℝ} (hx : 0 ≤ x) :
    markPsi α x ≤ α*|x-1|^α := by
  let θ := α-1
  have hθ : 0 ≤ θ := sub_nonneg.mpr hα.le
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hD (v : ℝ) : HasDerivAt (markPsi α) (α*(v^θ-1)) v := by
    have h := ((Real.hasDerivAt_rpow_const (x := v) (Or.inr hα.le)).sub_const 1).sub
      (((hasDerivAt_id v).sub_const 1).const_mul α)
    convert h using 1
    · rfl
    · dsimp [θ]; ring
  have hdiff (v : ℝ) (hv : 0 ≤ v) : |v^θ-1| ≤ |v-1|^θ := by
    rcases le_total v 1 with hv1 | hv1
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one hv hv1 hθ)),abs_of_nonpos (sub_nonpos.mpr hv1)]
      have h := Real.rpow_add_le_add_rpow hv (sub_nonneg.mpr hv1) hθ hθ1
      rw [show v+(1-v)=1 by ring,Real.one_rpow] at h
      linarith [show (-(v-1))^θ=(1-v)^θ by rw [neg_sub]]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow hv1 hθ)),abs_of_nonneg (sub_nonneg.mpr hv1)]
      have h := Real.rpow_add_le_add_rpow (by norm_num : 0 ≤ (1:ℝ)) (sub_nonneg.mpr hv1) hθ hθ1
      rw [show 1+(v-1)=v by ring,Real.one_rpow] at h
      linarith
  let S := Icc (min 1 x) (max 1 x)
  have hbound (v : ℝ) (hv : v ∈ S) : ‖deriv (markPsi α) v‖ ≤ α*|x-1|^θ := by
    rw [(hD v).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (zero_lt_one.trans hα)]
    apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hα).le
    apply (hdiff v ((le_min zero_le_one hx).trans hv.1)).trans
    apply Real.rpow_le_rpow (abs_nonneg _) _ hθ
    rcases le_total x 1 with hx1 | hx1
    · have hl : x ≤ v := by simpa [S,min_eq_right hx1] using hv.1
      have hr : v ≤ 1 := by simpa [S,max_eq_left hx1] using hv.2
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
    · have hl : 1 ≤ v := by simpa [S,min_eq_left hx1] using hv.1
      have hr : v ≤ x := by simpa [S,max_eq_right hx1] using hv.2
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := markPsi α) (𝕜 := ℝ) (s := S)
    (fun v _ => (hD v).differentiableAt) hbound (convex_Icc _ _)
    (show (1:ℝ) ∈ S from ⟨min_le_left _ _,le_max_left _ _⟩) (show x ∈ S from ⟨min_le_right _ _,le_max_right _ _⟩)
  have hn : markPsi α 1 = 0 := by simp [markPsi]
  rw [hn,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  apply (le_abs_self _).trans (h.trans_eq _)
  rw [mul_assoc,← Real.rpow_add_one' (abs_nonneg _) (by dsimp [θ]; linarith : θ+1 ≠ 0)]
  dsimp [θ]; rw [sub_add_cancel]

noncomputable def criticalPsiCost (d : ℕ) (α p t : ℝ) : ℝ :=
  α * (criticalRateConstant d α p t)^α * (2:ℝ)^(α-1) * α

theorem criticalPsiCost_nonneg (d : ℕ) {α p t : ℝ} (hα : 0 ≤ α) :
    0 ≤ criticalPsiCost d α p t := by
  have h : 0 ≤ criticalRateConstant d α p t := ENNReal.toReal_nonneg
  unfold criticalPsiCost
  positivity

/-- Sharp cutoff dependence of the convexity remainder, uniformly in space and time. -/
theorem lintegral_markPsi_rate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β a b p t : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hp : α < p)
    (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1)
    (q : ℝ × (Fin d → ℝ)) (hs : 0 ≤ q.1) (ht : q.1 ≤ t) :
    (∫⁻ ω, ‖markPsi α (cutoffSol α β a b (N ω) q).toReal‖ₑ ∂P) ≤
      ENNReal.ofReal (criticalPsiCost d α p t * β^α * (1+Real.log b)) := by
  let f := fun ω => (cutoffSol α β a b (N ω) q).toReal-1
  let K := criticalRateConstant d α p t
  let m := α*β^α*Real.log b
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg (zero_lt_one.trans hα).le (Real.rpow_nonneg hβ.le _)) (Real.log_nonneg hb)
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hα0 := zero_lt_one.trans hα
  have hf : Measurable f := ((measurable_cutoffSol.comp (measurable_const.prodMk measurable_id :
    Measurable fun ω : Ω => (q,ω))).ennreal_toReal).sub measurable_const
  have h := critical_field_centered_explicit hN hα hp hp2 hd t (hs.trans ht) hβ hβ1 ha ha1 hb hlog q hs ht
  change eLpNorm f (ENNReal.ofReal α) P ≤ ENNReal.ofReal (K*(β+m^(1/α))) at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,ENNReal.toReal_ofReal hα0.le] at h
  have hpow := ENNReal.rpow_le_rpow h hα0.le
  rw [← ENNReal.rpow_mul,one_div_mul_cancel hα0.ne',ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le,Real.mul_rpow hK (by positivity)] at hpow
  have hsum : (β+m^(1/α))^α ≤ (2:ℝ)^(α-1)*(β^α + m) := by
    let b₁ : ℝ≥0 := ⟨β,hβ.le⟩
    let b₂ : ℝ≥0 := ⟨m^(1/α),Real.rpow_nonneg hm _⟩
    have he := NNReal.rpow_add_le_mul_rpow_add_rpow b₁ b₂ hα.le
    have he' : (β+m^(1/α))^α ≤ (2:ℝ)^(α-1)*(β^α+(m^(1/α))^α) := by exact_mod_cast he
    rwa [← Real.rpow_mul hm,one_div_mul_cancel hα0.ne',Real.rpow_one] at he'
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal α * ‖f ω‖ₑ^α ∂P := by
      apply lintegral_mono; intro ω
      dsimp only
      rw [Real.eNorm_eq_ofReal (markPsi_nonneg hα.le ENNReal.toReal_nonneg),
        Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le,← ENNReal.ofReal_mul hα0.le]
      exact ENNReal.ofReal_le_ofReal (markPsi_le_centered_rpow hα (hp.trans hp2) ENNReal.toReal_nonneg)
    _ ≤ ENNReal.ofReal (α*(K^α * (β+m^(1/α))^α)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hα0.le]
      exact mul_le_mul' le_rfl hpow
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hK _)) hα0.le).trans
      dsimp [criticalPsiCost]
      change _ ≤ α*K^α*2^(α-1)*α*β^α*(1+Real.log b)
      have hc : 0 ≤ α*K^α*2^(α-1)*β^α := by positivity
      have hdiff := mul_nonneg hc (sub_nonneg.mpr hα.le)
      dsimp only [m]
      linarith only [hdiff]


/-- A finite cap on the critical mark moment gives a uniform bound on the
convexity remainder, with the actual cutoff retained on the right. -/
theorem lintegral_markPsi_rate_bounded {d : ℕ} {α p t L : ℝ}
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (ht : 0 ≤ t) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N], SatisfiesMecke N P (intensity d α) →
      ∀ {β a b : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b → α*β^α*Real.log b ≤ L →
      ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ t →
      (∫⁻ ω, ‖markPsi α (cutoffSol α β a b (N ω) q).toReal‖ₑ ∂P) ≤
      ENNReal.ofReal (D*β^α*(1+Real.log b)) := by
  obtain ⟨C,hC,H⟩ := cutoff_field_moments_bounded hα hp hp2 hd ht hL
  have hα0 := (zero_lt_one.trans hα).le
  refine ⟨α*C,mul_nonneg hα0 hC.le,?_⟩
  intro Ω _ P _ N _ hN β a b hβ hβ1 ha ha1 hb hm q hs hst
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal α * ‖(cutoffSol α β a b (N ω) q).toReal-1‖ₑ^α ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [Real.eNorm_eq_ofReal (markPsi_nonneg hα.le ENNReal.toReal_nonneg),
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0,
        ← ENNReal.ofReal_mul hα0]
      exact ENNReal.ofReal_le_ofReal (markPsi_le_centered_rpow hα (hp.trans hp2) ENNReal.toReal_nonneg)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc α C,
        mul_assoc α, ENNReal.ofReal_mul hα0]
      exact mul_le_mul' le_rfl (H hN hβ hβ1 ha ha1 hb hm q hs hst).2

end StablePAM.SectionFour
