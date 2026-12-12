import StablePAM.Comparison.ComparisonResponse
import StablePAM.Comparison.ComparisonMarks

/-! Mark integration in the signed covariance estimate of (4.11). -/
open MeasureTheory ProbabilityTheory Set ENNReal Function
namespace StablePAM.SectionFour
open WindowFubini
attribute [local irreducible] cutoffSol cutoffM compensatedM heat
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b R t s r p : ℝ}

noncomputable def markResponseCost (α A B : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (α/((2-α)*(α-1))) * ENNReal.ofReal A^(2-α) * ENNReal.ofReal B^(α-1)

private theorem mark_response_integral {U D : Ω → ℝ≥0∞} (hU : Measurable U) (hD : Measurable D)
    {A B : ℝ} (ha : 1 < α) (ha2 : α < 2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ k, ∫⁻ ω, U ω * (ENNReal.ofReal k * min (ENNReal.ofReal A)
      (ENNReal.ofReal (B*(D ω).toReal) * ENNReal.ofReal k)) ∂P ∂levyMeasure α) ≤
    markResponseCost α A B * ∫⁻ ω, U ω * D ω^(α-1) ∂P := by
  have θ : 0 ≤ α-1 := sub_nonneg.mpr ha.le
  have hm : Measurable (fun v : ℝ × Ω => U v.2 * (ENNReal.ofReal v.1 * min (ENNReal.ofReal A)
      (ENNReal.ofReal (B*(D v.2).toReal) * ENNReal.ofReal v.1))) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul (markResponseCost α A B) (f := fun ω => U ω * D ω^(α-1)) (hU.mul (hD.pow_const _))]
  apply lintegral_mono; intro ω
  dsimp only
  rw [lintegral_const_mul _ (by fun_prop),lintegral_mark_min ha ha2 hA (mul_nonneg hB ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hB,ENNReal.mul_rpow_of_nonneg _ _ θ]
  unfold markResponseCost
  calc
    _ ≤ U ω * (ENNReal.ofReal (α / ((2-α)*(α-1))) * ENNReal.ofReal A^(2-α) *
          (ENNReal.ofReal B^(α-1) * D ω^(α-1))) := by gcongr; exact ENNReal.ofReal_toReal_le
    _ = _ := by ac_rfl

private theorem measurable_response_fixed (r : ℝ) (w : Fin d → ℝ) :
    Measurable fun ω => response α β a b R t s r w (N ω) := by
  have hU := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((r,w),v.1))
  have hK := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := b) r w).comp
    (by fun_prop : Measurable fun v : Ω × (Fin d → ℝ) => ((s,v.2),v.1))
  exact (hU.mul hK).lintegral_prod_right'

private noncomputable def insertedCovariance (α β a b R t s : ℝ) (y : Fin d → ℝ) (f : ℝ → ℝ)
    (z : Atom (Fin d → ℝ)) (n : Measure (Atom (Fin d → ℝ))) : ℝ :=
  (link heat (weight β a b) 0 (s,y) z).toReal * (cutoffSol α β a b n (z.1,z.2.1)).toReal *
  (f (cutoffM α β a b R t s (n + Measure.dirac z)) - f (cutoffM α β a b R t s n))

private theorem measurable_insertedCovariance (y : Fin d → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun v : Atom (Fin d → ℝ) × Ω => insertedCovariance α β a b R t s y f v.1 (N v.2) := by
  have hL := (measurable_link heat (weight β a b) 0 measurable_heat (measurable_weight _ _ _)).comp
    (by fun_prop : Measurable fun v : Atom (Fin d → ℝ) × Ω => ((s,y),v.1))
  have hU := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := b)).comp
    (by fun_prop : Measurable fun v : Atom (Fin d → ℝ) × Ω => ((v.1.1,v.1.2.1),v.2))
  exact (hL.ennreal_toReal.mul hU.ennreal_toReal).mul ((hf.comp (measurable_cutoffM_insert _ _ _ _ _ _ _)).sub
    ((hf.comp (measurable_cutoffM _ _ _ _ _ _ _)).comp measurable_snd))

private theorem insertedCovariance_mark_bound_bounded (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlog : α*β^α*Real.log b ≤ Λ)
    (hR : 0 < R) (hr : 0 < r) (hrs : r < s) (hst : s ≤ t) (y w : Fin d → ℝ)
    {f : ℝ → ℝ} {B L : ℝ} (hB : ∀ x, |f x| ≤ B) (hL : 0 ≤ L)
    (hlip : ∀ x z, |f x - f z| ≤ L * |x-z|) :
    (∫⁻ k, ∫⁻ ω, ‖insertedCovariance α β a b R t s y f (r,w,k) (N ω)‖ₑ ∂P ∂levyMeasure α) ≤
      (ENNReal.ofReal β * heat (s-r) y w) * (markResponseCost α (2*B) (L*R^(-(d:ℝ)/α)) *
        (2 * ENNReal.ofReal (criticalFieldCostBounded d α p t Λ))) := by
  let U := fun ω => cutoffSol α β a b (N ω) (r,w)
  let D := fun ω => response α β a b R t s r w (N ω)
  let J := R^(-(d:ℝ)/α)
  let C := ENNReal.ofReal β * heat (s-r) y w
  have hj : 0 ≤ J := Real.rpow_nonneg hR.le _
  have hU : Measurable U := measurable_cutoffSol.comp (measurable_const.prodMk measurable_id :
    Measurable fun ω : Ω => ((r,w),ω))
  have hD : Measurable D := measurable_response_fixed r w
  let V := fun (k : ℝ) (ω : Ω) => U ω * (ENNReal.ofReal k * min (ENNReal.ofReal (2*B))
      (ENNReal.ofReal (L*J*(D ω).toReal) * ENNReal.ofReal k))
  have hV : Measurable (uncurry V) := by unfold V uncurry; fun_prop
  have hmajor (k : ℝ) : ∀ᵐ ω ∂P, ‖insertedCovariance α β a b R t s y f (r,w,k) (N ω)‖ₑ ≤ C * V k ω := by
    by_cases hk : k ∈ Ioc a b
    · have he := cutoffM_add_one hN hα hβ ha (ha1.trans hb) hR (r,w,k) hr hrs hst hk
      filter_upwards [he.1,he.2.1] with ω hDval hDpos
      let x := cutoffM α β a b R t s (N ω + Measure.dirac (r,w,k))
      let q := cutoffM α β a b R t s (N ω)
      have hdif : x-q = J*k*(D ω).toReal := hDval
      have hnn : 0 ≤ x-q := hDpos
      have h2B : |f x - f q| ≤ 2*B := by
        have h := abs_sub (f x) (f q)
        linarith [hB x,hB q]
      have hosc : ‖f x-f q‖ₑ ≤ min (ENNReal.ofReal (2*B))
          (ENNReal.ofReal (L*J*(D ω).toReal) * ENNReal.ofReal k) := by
        rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hL hj) ENNReal.toReal_nonneg)]
        apply le_min (ENNReal.ofReal_le_ofReal h2B)
        apply ENNReal.ofReal_le_ofReal
        calc |f x-f q| ≤ L*|x-q| := hlip x q
             _ = _ := by rw [abs_of_nonneg hnn,hdif]; ring
      have hw : weight β a b k = ENNReal.ofReal (β*k) := indicator_of_mem hk _
      change ‖(link heat (weight β a b) 0 (s,y) (r,w,k)).toReal * (U ω).toReal * (f x-f q)‖ₑ ≤ _
      simp only [eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,link_of_mem heat _ 0 ⟨hr,hrs⟩,hw,
        ENNReal.ofReal_mul hβ.le]
      calc _ ≤ (ENNReal.ofReal β * ENNReal.ofReal k * heat (s-r) y w) * U ω *
              min (ENNReal.ofReal (2*B)) (ENNReal.ofReal (L*J*(D ω).toReal) * ENNReal.ofReal k) :=
            mul_le_mul' (mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le) hosc
           _ = _ := by dsimp only [C,V]; ac_rfl
    · apply ae_of_all; intro ω
      simp [insertedCovariance,link_of_mem heat _ 0 ⟨hr,hrs⟩,weight,indicator_of_notMem hk]
  calc
    _ ≤ ∫⁻ k, ∫⁻ ω, C * V k ω ∂P ∂levyMeasure α :=
      lintegral_mono fun k => lintegral_mono_ae (hmajor k)
    _ = C * ∫⁻ k, ∫⁻ ω, V k ω ∂P ∂levyMeasure α := by
      have e (k : ℝ) := lintegral_const_mul (μ := P) C (f := V k) (hV.comp (measurable_const.prodMk measurable_id))
      simp_rw [e]
      exact lintegral_const_mul _ hV.lintegral_prod_right'
    _ ≤ C * (markResponseCost α (2*B) (L*J) * (2 * ENNReal.ofReal (criticalFieldCostBounded d α p t Λ))) := by
      apply mul_le_mul' le_rfl
      exact (mark_response_integral hU hD hα (hp.trans hp2) (by linarith [abs_nonneg (f 0),hB 0])
        (mul_nonneg hL hj)).trans (mul_le_mul' le_rfl
          (lintegral_field_response_le_bounded hN hα hβ.le hβ1 ha ha1 hb hp hp2 hd hΛ hlog hr.le hrs hst w))

/-- Pointwise covariance in (4.11), including the observation scale, cutoff-uniform
critical field moment, mark integration and the full space-time heat-kernel mass. -/
theorem cutoff_covariance_le_bounded (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlog : α*β^α*Real.log b ≤ Λ)
    (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) (y : Fin d → ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) {B L : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hL : 0 ≤ L) (hlip : ∀ x z, |f x-f z| ≤ L*|x-z|) :
    ‖∫ ω, ((cutoffSol α β a b (N ω) (s,y)).toReal-1) * f (compensatedM α β a b R t s (N ω)) ∂P‖ₑ ≤
    ENNReal.ofReal s * (ENNReal.ofReal β * (markResponseCost α (2*B) (L*R^(-(d:ℝ)/α)) *
        (2 * ENNReal.ofReal (criticalFieldCostBounded d α p t Λ)))) := by
  let V := fun (z : Atom (Fin d → ℝ)) (ω : Ω) => insertedCovariance α β a b R t s y f z (N ω)
  let F := fun z => ∫⁻ ω, ‖V z ω‖ₑ ∂P
  let C := markResponseCost α (2*B) (L*R^(-(d:ℝ)/α)) * (2 * ENNReal.ofReal (criticalFieldCostBounded d α p t Λ))
  have hV : Measurable (uncurry V) := measurable_insertedCovariance y hf
  have hF : Measurable F := hV.enorm.lintegral_prod_right'
  have hFr (r : ℝ) : Measurable fun x : (Fin d → ℝ) × ℝ => F (r,x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hfull (r : ℝ) :
      (∫⁻ w, ∫⁻ k, F (r,w,k) ∂levyMeasure α) ≤ (Ioo 0 s).indicator (fun _ => ENNReal.ofReal β*C) r := by
    by_cases hr : r ∈ Ioo 0 s
    · rw [indicator_of_mem hr]
      calc
        _ ≤ ∫⁻ w, heat (s-r) y w * (ENNReal.ofReal β*C) := by
          apply lintegral_mono; intro w
          exact (insertedCovariance_mark_bound_bounded hN hα hβ hβ1 ha ha1 hb hp hp2 hd hΛ hlog hR
            hr.1 hr.2 hst y w hB hL hlip).trans_eq (by dsimp [C]; ac_rfl)
        _ = _ := by
          have hh := measurable_heat.comp (by fun_prop : Measurable fun w : Fin d → ℝ => (s-r,y,w))
          rw [lintegral_mul_const (ENNReal.ofReal β * C) (f := heat (s-r) y) hh,
            heat_lintegral_eq_one (sub_pos.mpr hr.2),one_mul]
    · rw [indicator_of_notMem hr]
      have ez (w : Fin d → ℝ) (k : ℝ) : F (r,w,k) = 0 := by
        simp [F,V,insertedCovariance,link_of_not_mem heat _ 0 hr]
      simp [ez]
  rw [cutoff_covariance_add_one hN hα hβ.le ha (ha1.trans hb) hs hst y f hf hB]
  change ‖∫ z, ∫ ω, V z ω ∂P ∂intensity d α‖ₑ ≤ _
  calc
    _ ≤ ∫⁻ z, F z ∂intensity d α := (eNorm_integral_le_lintegral_eNorm _).trans
         (lintegral_mono fun z => eNorm_integral_le_lintegral_eNorm (V z))
    _ = ∫⁻ r, ∫⁻ w, ∫⁻ k, F (r,w,k) ∂levyMeasure α := by
      rw [intensity,lintegral_prod _ hF.aemeasurable]
      exact lintegral_congr fun r => lintegral_prod _ (hFr r).aemeasurable
    _ ≤ ∫⁻ r, (Ioo 0 s).indicator (fun _ => ENNReal.ofReal β*C) r := lintegral_mono hfull
    _ = _ := by simp [lintegral_indicator measurableSet_Ioo,Real.volume_Ioo,C,mul_comm]

/-- Pointwise covariance at unit budget. -/
theorem cutoff_covariance_le (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (hlog : α*β^α*Real.log b ≤ 1)
    (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) (y : Fin d → ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) {B L : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hL : 0 ≤ L) (hlip : ∀ x z, |f x-f z| ≤ L*|x-z|) :
    ‖∫ ω, ((cutoffSol α β a b (N ω) (s,y)).toReal-1) * f (compensatedM α β a b R t s (N ω)) ∂P‖ₑ ≤
    ENNReal.ofReal s * (ENNReal.ofReal β * (markResponseCost α (2*B) (L*R^(-(d:ℝ)/α)) *
        (2 * ENNReal.ofReal (criticalFieldCost d α p t)))) :=
  cutoff_covariance_le_bounded hN hα hβ hβ1 ha ha1 hb hp hp2 hd zero_le_one hlog hR hs hst y f hf hB hL hlip

end StablePAM.SectionFour
