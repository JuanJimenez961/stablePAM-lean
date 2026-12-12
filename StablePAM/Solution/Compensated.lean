/-
Compensated Poisson integrals with predictable integrands.

Let `N` be a random configuration of atoms `(time, position, mark)` that satisfies the Mecke
equation on a set `S` of atoms with intensity `μ` (`MeckeOn S N P μ`).  An integrand is a
function `G p m` of an atom `p` and of the configuration `m`.  The estimates use invariance under
insertion of one atom at or after the evaluation time. Strict-past dependence implies this
invariance. For the PAM solution, `PredictableField.lean` proves strict-past dependence
and joint predictability for the noise filtration.

The compensated integral at the configuration `m` is
`J(G)(m) = ∫ G(p, m) m(dp) − ∫ G(p, m) μ(dp)`.

Main results:
* `integral_integral_mecke`: the Mecke equation for signed integrands;
* `integral_compInt_eq_zero`: `E[J(G)] = 0` for predictable `G` with `E ∫ |G| dμ < ∞`;
* `lintegral_compInt_le`: `E|J(G)| ≤ 2 E ∫ |G| dμ`.
-/
import StablePAM.Moments.MarkSplit
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory ENNReal Set Function

namespace StablePAM

/-! ### Nested integrals of signed functions -/

section Nested

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- `∫∫ f = (∫∫ f⁺) − (∫∫ f⁻)` for a jointly measurable `f` with `∫∫ |f| < ∞`. -/
lemma integral_integral_eq_toReal_sub {Q : Measure A} {κ : Kernel A B} [IsSFiniteKernel κ]
    {f : A → B → ℝ} (hf : Measurable (uncurry f))
    (hint : ∫⁻ a, ∫⁻ b, ‖f a b‖ₑ ∂(κ a) ∂Q ≠ ∞) :
    ∫ a, ∫ b, f a b ∂(κ a) ∂Q
      = (∫⁻ a, ∫⁻ b, ENNReal.ofReal (f a b) ∂(κ a) ∂Q).toReal
        - (∫⁻ a, ∫⁻ b, ENNReal.ofReal (-f a b) ∂(κ a) ∂Q).toReal := by
  have hpm : Measurable fun u : A × B => ENNReal.ofReal (f u.1 u.2) :=
    ENNReal.measurable_ofReal.comp hf
  have hnm : Measurable fun u : A × B => ENNReal.ofReal (-f u.1 u.2) :=
    ENNReal.measurable_ofReal.comp hf.neg
  have hXm : Measurable fun a => ∫⁻ b, ENNReal.ofReal (f a b) ∂(κ a) := hpm.lintegral_kernel_prod_right'
  have hYm : Measurable fun a => ∫⁻ b, ENNReal.ofReal (-f a b) ∂(κ a) := hnm.lintegral_kernel_prod_right'
  have hle : ∀ a b, ENNReal.ofReal (f a b) ≤ ‖f a b‖ₑ := fun a b => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hle' : ∀ a b, ENNReal.ofReal (-f a b) ≤ ‖f a b‖ₑ := fun a b => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hX : ∫⁻ a, ∫⁻ b, ENNReal.ofReal (f a b) ∂(κ a) ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top hint (lintegral_mono fun a => lintegral_mono fun b => hle a b)
  have hY : ∫⁻ a, ∫⁻ b, ENNReal.ofReal (-f a b) ∂(κ a) ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top hint (lintegral_mono fun a => lintegral_mono fun b => hle' a b)
  have hnorm : Measurable fun a => ∫⁻ b, ‖f a b‖ₑ ∂(κ a) :=
    (hf.eNorm).lintegral_kernel_prod_right'
  have hae : ∀ᵐ a ∂Q, ∫⁻ b, ‖f a b‖ₑ ∂(κ a) < ∞ := ae_lt_top hnorm hint
  have hinner : ∀ᵐ a ∂Q, ∫ b, f a b ∂(κ a)
      = (∫⁻ b, ENNReal.ofReal (f a b) ∂(κ a)).toReal
        - (∫⁻ b, ENNReal.ofReal (-f a b) ∂(κ a)).toReal := by
    filter_upwards [hae] with a ha
    have hfa : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      ⟨hfa.aestronglyMeasurable, ha⟩
  rw [integral_congr_ae hinner,
    integral_sub (integrable_toReal_of_lintegral_ne_top hXm.aemeasurable hX)
      (integrable_toReal_of_lintegral_ne_top hYm.aemeasurable hY),
    integral_toReal hXm.aemeasurable (ae_lt_top hXm hX),
    integral_toReal hYm.aemeasurable (ae_lt_top hYm hY)]

/-- Integrability of the inner integral. -/
lemma integrable_integral_kernel {Q : Measure A} {κ : Kernel A B} [IsSFiniteKernel κ]
    {f : A → B → ℝ} (hf : Measurable (uncurry f))
    (hint : ∫⁻ a, ∫⁻ b, ‖f a b‖ₑ ∂(κ a) ∂Q ≠ ∞) :
    Integrable (fun a => ∫ b, f a b ∂(κ a)) Q := by
  refine ⟨(StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    hf.stronglyMeasurable).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hint.lt_top
  exact eNorm_integral_le_lintegral_eNorm _

end Nested

/-! ### Predictable integrands -/

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} {μ : Measure (Atom X)}

/-- `G p (m + δ_x) = G p m` when the time of `x` is at least the time of `p`. -/
def IsPredictableFun (G : Atom X → Measure (Atom X) → ℝ) : Prop :=
  ∀ p x m, p.1 ≤ x.1 → G p (m + Measure.dirac x) = G p m

/-- The compensated integral `∫ G(p, m) m(dp) − ∫ G(p, m) μ(dp)`. -/
noncomputable def compInt (G : Atom X → Measure (Atom X) → ℝ) (μ : Measure (Atom X))
    (m : Measure (Atom X)) : ℝ :=
  ∫ p, G p m ∂m - ∫ p, G p m ∂μ

omit [IsSFiniteKernel N] in
lemma measurable_comp_kernel {F : Atom X → Measure (Atom X) → ℝ} (hF : Measurable (uncurry F)) :
    Measurable fun u : Atom X × Ω => F u.1 (N u.2) :=
  hF.comp (measurable_fst.prodMk (N.measurable.comp measurable_snd))

omit [IsSFiniteKernel N] in
lemma measurable_comp_kernel_dirac {F : Atom X → Measure (Atom X) → ℝ}
    (hF : Measurable (uncurry F)) :
    Measurable fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1) :=
  hF.comp (measurable_fst.prodMk ((N.measurable.comp measurable_snd).add
    (Measure.measurable_dirac.comp measurable_fst)))

/-- **Signed Mecke equation.** -/
theorem integral_integral_mecke [SFinite P] [SFinite μ] {S : Set (Atom X)} (hM : MeckeOn S N P μ)
    {F : Atom X → Measure (Atom X) → ℝ} (hF1 : Measurable fun u : Atom X × Ω => F u.1 (N u.2))
    (hF2 : Measurable fun u : Atom X × Ω => F u.1 (N u.2 + Measure.dirac u.1))
    (hFS : ∀ p m, p ∉ S → F p m = 0)
    (hint : ∫⁻ ω, ∫⁻ p, ‖F p (N ω)‖ₑ ∂(N ω) ∂P ≠ ∞) :
    ∫ ω, ∫ p, F p (N ω) ∂(N ω) ∂P = ∫ p, ∫ ω, F p (N ω + Measure.dirac p) ∂P ∂μ := by
  -- the three Mecke equations
  have hmk : ∀ g : ℝ → ℝ≥0∞, Measurable g → g 0 = 0 →
      ∫⁻ ω, ∫⁻ p, g (F p (N ω)) ∂(N ω) ∂P
        = ∫⁻ p, ∫⁻ ω, g (F p (N ω + Measure.dirac p)) ∂P ∂μ := by
    intro g hg hg0
    exact hM.mecke (fun p m => g (F p m)) (fun p m hp => by rw [hFS p m hp, hg0])
      (hg.comp hF1) (hg.comp hF2)
  have hn := hmk (fun r => ‖r‖ₑ) measurable_eNorm (by simp)
  have hp := hmk (fun r => ENNReal.ofReal r) ENNReal.measurable_ofReal (by simp)
  have hq := hmk (fun r => ENNReal.ofReal (-r)) (ENNReal.measurable_ofReal.comp measurable_neg)
    (by simp)
  -- the kernels
  have hK1 : ∀ ω, (N : Kernel Ω (Atom X)) ω = N ω := fun _ => rfl
  have hfR : Measurable (uncurry fun (p : Atom X) (ω : Ω) => F p (N ω + Measure.dirac p)) := hF2
  have hfL : Measurable (uncurry fun (ω : Ω) (p : Atom X) => F p (N ω)) := hF1.comp measurable_swap
  have h1 := integral_integral_eq_toReal_sub (Q := P) (κ := N) hfL hint
  have h2 := integral_integral_eq_toReal_sub (Q := μ) (κ := Kernel.const (Atom X) P) hfR
    (by simp only [Kernel.const_apply]; rw [← hn]; exact hint)
  simp only [Kernel.const_apply] at h2
  rw [h1, h2, hp, hq]

/-- **Predictable compensation, mean zero.**  For predictable `G` that vanishes outside `S`,
with `E ∫ |G| dμ < ∞`: `E[J(G)] = 0`. -/
theorem integral_compInt_eq_zero [SFinite P] [SFinite μ] {S : Set (Atom X)}
    (hM : MeckeOn S N P μ) {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS : ∀ p m, p ∉ S → G p m = 0) (hpred : IsPredictableFun G)
    (hint : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P ≠ ∞) :
    ∫ ω, compInt G μ (N ω) ∂P = 0 := by
  have hmk : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P := by
    rw [hM.mecke (fun p m => ‖G p m‖ₑ) (fun p m hp => by rw [hGS p m hp]; simp)
      (measurable_comp_kernel hG).eNorm (measurable_comp_kernel_dirac hG).eNorm]
    simp_rw [hpred _ _ _ le_rfl]
    have hm : Measurable (uncurry fun (p : Atom X) (ω : Ω) => ‖G p (N ω)‖ₑ) :=
      (measurable_comp_kernel (N := N) hG).eNorm
    exact lintegral_lintegral_swap hm.aemeasurable
  have hint' : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) ∂P ≠ ∞ := by rw [hmk]; exact hint
  have hfL : Measurable (uncurry fun (ω : Ω) (p : Atom X) => G p (N ω)) :=
    (measurable_comp_kernel (N := N) hG).comp measurable_swap
  have hI1 := integrable_integral_kernel (Q := P) (κ := N) hfL hint'
  have hI2 := integrable_integral_kernel (Q := P) (κ := Kernel.const Ω μ) hfL
    (by simp only [Kernel.const_apply]; exact hint)
  simp only [Kernel.const_apply] at hI2
  unfold compInt
  rw [integral_sub hI1 hI2, integral_integral_mecke hM (measurable_comp_kernel hG)
    (measurable_comp_kernel_dirac hG) hGS hint']
  simp_rw [hpred _ _ _ le_rfl]
  rw [integral_integral_swap]
  · simp
  · refine ⟨(hfL.comp measurable_swap).aestronglyMeasurable, ?_⟩
    show ∫⁻ a, ‖G a.1 (N a.2)‖ₑ ∂(μ.prod P) < ∞
    have hm : Measurable fun a : Atom X × Ω => ‖G a.1 (N a.2)‖ₑ :=
      (measurable_comp_kernel (N := N) hG).eNorm
    rw [lintegral_prod _ hm.aemeasurable,
      lintegral_lintegral_swap (f := fun (p : Atom X) (ω : Ω) => ‖G p (N ω)‖ₑ) hm.aemeasurable]
    exact hint.lt_top

/-- **`L¹` bound.**  `E|J(G)| ≤ 2 E ∫ |G| dμ` for predictable `G` that vanishes outside `S`. -/
theorem lintegral_compInt_le [SFinite P] [SFinite μ] {S : Set (Atom X)} (hM : MeckeOn S N P μ)
    {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS : ∀ p m, p ∉ S → G p m = 0) (hpred : IsPredictableFun G) :
    ∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ∂P ≤ 2 * ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P := by
  have hmk : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P := by
    rw [hM.mecke (fun p m => ‖G p m‖ₑ) (fun p m hp => by rw [hGS p m hp]; simp)
      (measurable_comp_kernel hG).eNorm (measurable_comp_kernel_dirac hG).eNorm]
    simp_rw [hpred _ _ _ le_rfl]
    have hm : Measurable (uncurry fun (p : Atom X) (ω : Ω) => ‖G p (N ω)‖ₑ) :=
      (measurable_comp_kernel (N := N) hG).eNorm
    exact lintegral_lintegral_swap hm.aemeasurable
  have hpt : ∀ ω, ‖compInt G μ (N ω)‖ₑ
      ≤ ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) + ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ := fun ω => by
    unfold compInt
    exact (eNorm_sub_le).trans (add_le_add (eNorm_integral_le_lintegral_eNorm _)
      (eNorm_integral_le_lintegral_eNorm _))
  have hm1 : Measurable fun ω => ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) := by
    have h := ((measurable_comp_kernel (N := N) hG).comp measurable_swap).eNorm
    exact h.lintegral_kernel_prod_right'
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm1, hmk, two_mul]

/-! ### Counts -/

section Counts

variable [SFinite μ] {S S₀ : Set (Atom X)}

omit [IsSFiniteKernel N] [SFinite μ] in
lemma lintegral_count_on (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀) (h₀ : S₀ ⊆ S) :
    ∫⁻ ω, N ω S₀ ∂P = μ S₀ * P univ := by
  have hI : Measurable (S₀.indicator fun _ : Atom X => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hS₀
  have h := hM.mecke (fun p _ => S₀.indicator (fun _ => (1 : ℝ≥0∞)) p)
    (fun p m hp => indicator_of_notMem (fun h => hp (h₀ h)) _) (hI.comp measurable_fst)
    (hI.comp measurable_fst)
  have hL : ∀ ω, ∫⁻ p, S₀.indicator (fun _ => (1 : ℝ≥0∞)) p ∂(N ω) = N ω S₀ := fun ω => by
    rw [lintegral_indicator_const hS₀, one_mul]
  simp_rw [hL, lintegral_const] at h
  rw [h, lintegral_mul_const _ hI, lintegral_indicator_const hS₀, one_mul]

omit [IsSFiniteKernel N] [SFinite μ] in
lemma lintegral_count_sq_on (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀) (h₀ : S₀ ⊆ S) :
    ∫⁻ ω, N ω S₀ * N ω S₀ ∂P = μ S₀ * (μ S₀ * P univ + P univ) := by
  have hI : Measurable (S₀.indicator fun _ : Atom X => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hS₀
  have hc : Measurable fun m : Measure (Atom X) => m S₀ := Measure.measurable_coe hS₀
  have hNd : Measurable fun u : Atom X × Ω => N u.2 + Measure.dirac u.1 :=
    (N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)
  have h := hM.mecke (fun p m => S₀.indicator (fun _ => (1 : ℝ≥0∞)) p * m S₀)
    (fun p m hp => by rw [indicator_of_notMem (fun h => hp (h₀ h)), zero_mul])
    ((hI.comp measurable_fst).mul (hc.comp (N.measurable.comp measurable_snd)))
    ((hI.comp measurable_fst).mul (hc.comp hNd))
  have hL : ∀ ω, ∫⁻ p, S₀.indicator (fun _ => (1 : ℝ≥0∞)) p * N ω S₀ ∂(N ω) = N ω S₀ * N ω S₀ :=
    fun ω => by rw [lintegral_mul_const _ hI, lintegral_indicator_const hS₀, one_mul]
  have hR : ∀ p, ∫⁻ ω, S₀.indicator (fun _ => (1 : ℝ≥0∞)) p * (N ω + Measure.dirac p) S₀ ∂P
      = S₀.indicator (fun _ => μ S₀ * P univ + P univ) p := by
    intro p
    by_cases hp : p ∈ S₀
    · rw [indicator_of_mem hp]
      simp only [indicator_of_mem hp, one_mul, FunLike.coe_add, Pi.add_apply,
        Measure.dirac_apply_of_mem hp]
      rw [lintegral_add_right _ measurable_const, lintegral_count_on hM hS₀ h₀, lintegral_const,
        one_mul]
    · simp [indicator_of_notMem hp]
  simp_rw [hL, hR] at h
  rw [h, lintegral_indicator hS₀, setLIntegral_const, mul_comm]

end Counts

/-! ### The `L²` isometry -/

section Isometry

variable [IsFiniteMeasure P] [SFinite μ] {S S₀ : Set (Atom X)}

omit [IsSFiniteKernel N] in
lemma enorm_integral_le_count {G : Atom X → Measure (Atom X) → ℝ} (_hG : Measurable (uncurry G))
    {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M) (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0)
    (hS₀ : MeasurableSet S₀) (m m' : Measure (Atom X)) :
    ‖∫ p, G p m ∂m'‖ₑ ≤ ENNReal.ofReal M * m' S₀ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator_const hS₀]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ S₀
  · rw [indicator_of_mem hp, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hGb p m)
  · rw [indicator_of_notMem hp, hGS₀ p m hp]
    simp

omit [IsSFiniteKernel N] in
lemma integrable_of_bounded {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M) (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0)
    (hS₀ : MeasurableSet S₀) (m m' : Measure (Atom X)) (hm' : m' S₀ ≠ ∞) :
    Integrable (fun p => G p m) m' := by
  refine ⟨(hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖G p m‖ₑ ∂m' < ∞
  refine lt_of_le_of_lt (b := ENNReal.ofReal M * m' S₀) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm'.lt_top)
  rw [← lintegral_indicator_const hS₀]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ S₀
  · rw [indicator_of_mem hp, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hGb p m)
  · rw [indicator_of_notMem hp, hGS₀ p m hp]
    simp

lemma measurable_compInt_kernel {A : Type*} [MeasurableSpace A] (κ : Kernel A (Atom X))
    [IsSFiniteKernel κ] {G : Atom X → Measure (Atom X) → ℝ}
    (hG : Measurable (uncurry G)) : Measurable fun a => compInt G μ (κ a) := by
  have h1 := StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    (f := fun a p => G p (κ a)) (hG.comp ((measurable_snd).prodMk
      (κ.measurable.comp measurable_fst))).stronglyMeasurable
  have h2 := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const A μ)
    (f := fun a p => G p (κ a)) (hG.comp ((measurable_snd).prodMk
      (κ.measurable.comp measurable_fst))).stronglyMeasurable
  simp only [Kernel.const_apply] at h2
  exact h1.measurable.sub h2.measurable

/-- The change of the integrand when an atom `p` is added. -/
noncomputable def addAtom (G : Atom X → Measure (Atom X) → ℝ) (p : Atom X) :
    Atom X → Measure (Atom X) → ℝ :=
  fun y m => G y (m + Measure.dirac p) - G y m

omit [IsSFiniteKernel N] [IsFiniteMeasure P] [SFinite μ] in
/-- Adding an atom `p` to a configuration with `m(S₀) < ∞`. -/
lemma compInt_add_dirac {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M) (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0)
    (hS₀ : MeasurableSet S₀) (hμ₀ : μ S₀ ≠ ∞) (hpred : IsPredictableFun G) (p : Atom X)
    (m : Measure (Atom X)) (hm : m S₀ ≠ ∞) :
    compInt G μ (m + Measure.dirac p)
      = compInt G μ m + G p m + compInt (addAtom G p) μ m := by
  have hI := integrable_of_bounded hG hGb hGS₀ hS₀
  unfold compInt addAtom
  have hδ : (Measure.dirac p) S₀ ≠ ∞ := measure_ne_top _ _
  rw [integral_add_measure (hI _ m hm) (hI _ _ hδ),
    integral_dirac' (fun x => G x (m + Measure.dirac p)) p
      (hG.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable,
    hpred p p m le_rfl, integral_sub (hI _ m hm) (hI _ m hm), integral_sub (hI _ μ hμ₀) (hI _ μ hμ₀)]
  ring

omit [IsSFiniteKernel N] [IsFiniteMeasure P] [SFinite μ] in
lemma isPredictableFun_mul_addAtom {G : Atom X → Measure (Atom X) → ℝ}
    (hpred : IsPredictableFun G) (p : Atom X) :
    IsPredictableFun fun y m => G p m * addAtom G p y m := by
  intro y x m hyx
  simp only [addAtom]
  by_cases hpx : p.1 ≤ x.1
  · rw [hpred p x m hpx, add_right_comm, hpred y x (m + Measure.dirac p) hyx, hpred y x m hyx]
  · have hyp : y.1 ≤ p.1 := hyx.trans (le_of_lt (not_le.mp hpx))
    rw [hpred y p (m + Measure.dirac x) hyp, hpred y p m hyp]
    ring

omit [IsSFiniteKernel N] [IsFiniteMeasure P] [SFinite μ] in
lemma enorm_le_indicator {G : Atom X → Measure (Atom X) → ℝ} {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M)
    (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0) (p : Atom X) (m : Measure (Atom X)) :
    ‖G p m‖ₑ ≤ S₀.indicator (fun _ => ENNReal.ofReal M) p := by
  by_cases hp : p ∈ S₀
  · rw [indicator_of_mem hp, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hGb p m)
  · rw [indicator_of_notMem hp, hGS₀ p m hp]
    simp

omit [IsSFiniteKernel N] [IsFiniteMeasure P] [SFinite μ] in
lemma integrable_of_lintegral_enorm_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f ν) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∫⁻ a, ‖f a‖ₑ ∂ν ≤ C) : Integrable f ν :=
  ⟨hf, lt_of_le_of_lt h hC.lt_top⟩

/-- **`L²` isometry.**  For a bounded predictable `G` that vanishes outside a set `S₀ ⊆ S` of
finite intensity: `E[J(G)²] = E ∫ G² dμ`. -/
theorem integral_compInt_sq (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀) (h₀ : S₀ ⊆ S)
    (hμ₀ : μ S₀ ≠ ∞) {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M) (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0)
    (hpred : IsPredictableFun G) :
    ∫ ω, compInt G μ (N ω) ^ 2 ∂P = ∫ ω, ∫ p, G p (N ω) ^ 2 ∂μ ∂P := by
  have hSS : ∀ p, p ∉ S → p ∉ S₀ := fun p hp h => hp (h₀ h)
  have hI := integrable_of_bounded hG hGb hGS₀ hS₀
  have hb := enorm_integral_le_count hG hGb hGS₀ hS₀
  have hcm : Measurable fun ω => N ω S₀ := (Measure.measurable_coe hS₀).comp N.measurable
  have hcount : ∫⁻ ω, N ω S₀ ∂P ≠ ∞ := by
    rw [lintegral_count_on hM hS₀ h₀]
    exact ENNReal.mul_ne_top hμ₀ (measure_ne_top _ _)
  have hNS : ∀ᵐ ω ∂P, N ω S₀ ≠ ∞ := by
    filter_upwards [ae_lt_top hcm hcount] with ω h
    exact h.ne
  -- the bound `Y = M (N(S₀) + μ(S₀))`
  set K := ENNReal.ofReal M with hK
  set Y : Ω → ℝ≥0∞ := fun ω => K * (N ω S₀ + μ S₀) with hY
  have hYm : Measurable Y := (hcm.add_const _).const_mul _
  have hJb : ∀ m, ‖compInt G μ m‖ₑ ≤ K * (m S₀ + μ S₀) := fun m => by
    unfold compInt
    rw [mul_add]
    exact eNorm_sub_le.trans (add_le_add (hb m m) (hb m μ))
  have hY2 : ∫⁻ ω, Y ω * Y ω ∂P ≠ ∞ := by
    have e : ∀ ω, Y ω * Y ω = K * K * (N ω S₀ * N ω S₀) + (2 * K * K * μ S₀) * N ω S₀
        + K * K * μ S₀ * μ S₀ := fun ω => by simp only [hY]; ring
    simp_rw [e]
    have hsq : Measurable fun ω => N ω S₀ * N ω S₀ := hcm.mul hcm
    have hsq' : Measurable fun ω => K * K * (N ω S₀ * N ω S₀) := hsq.const_mul _
    rw [lintegral_add_right _ measurable_const, lintegral_add_left hsq',
      lintegral_const_mul _ hsq, lintegral_const_mul _ hcm,
      lintegral_count_sq_on hM hS₀ h₀, lintegral_count_on hM hS₀ h₀, lintegral_const]
    have hK' : K ≠ ∞ := by simp [hK]
    have hP : P univ ≠ ∞ := measure_ne_top _ _
    finiteness
  have hK' : K ≠ ∞ := by simp [hK]
  have hY1 : ∫⁻ ω, Y ω ∂P ≠ ∞ := by
    simp only [hY]
    rw [lintegral_const_mul _ (hcm.add_const _), lintegral_add_right _ measurable_const,
      lintegral_count_on hM hS₀ h₀, lintegral_const]
    have hP : P univ ≠ ∞ := measure_ne_top _ _
    finiteness
  have hP : P univ ≠ ∞ := measure_ne_top _ _
  set J : Ω → ℝ := fun ω => compInt G μ (N ω) with hJ
  have hJm : Measurable J := measurable_compInt_kernel N hG
  have hGNm : Measurable (uncurry fun (ω : Ω) (p : Atom X) => G p (N ω)) :=
    (measurable_comp_kernel (N := N) hG).comp measurable_swap
  have hAm : Measurable fun ω => ∫ p, G p (N ω) ∂(N ω) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := N) hGNm.stronglyMeasurable).measurable
  have hBm : Measurable fun ω => ∫ p, G p (N ω) ∂μ := by
    have h := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const Ω μ)
      hGNm.stronglyMeasurable
    simp only [Kernel.const_apply] at h
    exact h.measurable
  have hJY : ∀ ω, ‖J ω‖ₑ ≤ Y ω := fun ω => hJb (N ω)
  have hAY : ∀ ω, ‖∫ p, G p (N ω) ∂(N ω)‖ₑ ≤ Y ω := fun ω =>
    (hb _ _).trans (mul_le_mul' le_rfl le_self_add)
  have hBY : ∀ ω, ‖∫ p, G p (N ω) ∂μ‖ₑ ≤ Y ω := fun ω =>
    (hb _ _).trans (mul_le_mul' le_rfl le_add_self)
  have hGK : ∀ p m, ‖G p m‖ₑ ≤ K := fun p m =>
    (enorm_le_indicator hGb hGS₀ p m).trans
      (Set.indicator_le (g := fun _ => K) (fun _ _ => le_rfl) p)
  have iJA : Integrable (fun ω => J ω * ∫ p, G p (N ω) ∂(N ω)) P :=
    integrable_of_lintegral_enorm_le (hJm.mul hAm).aestronglyMeasurable hY2
      (lintegral_mono fun ω => by rw [eNorm_mul]; exact mul_le_mul' (hJY ω) (hAY ω))
  have iJB : Integrable (fun ω => J ω * ∫ p, G p (N ω) ∂μ) P :=
    integrable_of_lintegral_enorm_le (hJm.mul hBm).aestronglyMeasurable hY2
      (lintegral_mono fun ω => by rw [eNorm_mul]; exact mul_le_mul' (hJY ω) (hBY ω))
  -- step 1: `J² = J A − J B`
  have e1 : ∫ ω, J ω ^ 2 ∂P = ∫ ω, J ω * ∫ p, G p (N ω) ∂(N ω) ∂P
      - ∫ ω, J ω * ∫ p, G p (N ω) ∂μ ∂P := by
    rw [← integral_sub iJA iJB]
    congr 1
    funext ω
    simp only [hJ, compInt]
    ring
  -- step 2: the compensator part
  have hGJm : Measurable fun u : Atom X × Ω => G u.1 (N u.2) * J u.2 :=
    (measurable_comp_kernel hG).mul (hJm.comp measurable_snd)
  have e2 : ∫ ω, J ω * ∫ p, G p (N ω) ∂μ ∂P = ∫ p, ∫ ω, G p (N ω) * J ω ∂P ∂μ := by
    have e : ∀ ω, J ω * ∫ p, G p (N ω) ∂μ = ∫ p, G p (N ω) * J ω ∂μ := fun ω => by
      rw [integral_mul_const, mul_comm]
    simp_rw [e]
    refine integral_integral_swap ?_
    refine integrable_of_lintegral_enorm_le
      ((hGJm.comp measurable_swap).aestronglyMeasurable) (C := K * μ S₀ * ∫⁻ ω, Y ω ∂P)
      (by finiteness) ?_
    show ∫⁻ a, ‖G a.2 (N a.1) * J a.1‖ₑ ∂(P.prod μ) ≤ _
    have hm : Measurable fun a : Ω × Atom X => ‖G a.2 (N a.1) * J a.1‖ₑ :=
      (hGJm.comp measurable_swap).eNorm
    rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hYm]
    refine lintegral_mono fun ω => ?_
    simp_rw [eNorm_mul]
    have hmω : Measurable fun y => ‖G y (N ω)‖ₑ :=
      (hG.comp (measurable_id.prodMk measurable_const)).eNorm
    rw [lintegral_mul_const _ hmω]
    refine mul_le_mul' ?_ (hJY ω)
    rw [← lintegral_indicator_const hS₀]
    exact lintegral_mono fun p => enorm_le_indicator hGb hGS₀ p _
  -- step 3: the Mecke equation
  obtain ⟨κ', hκ'⟩ : ∃ κ' : Kernel (Atom X × Ω) (Atom X),
      κ' = N.comap Prod.snd measurable_snd + Kernel.deterministic Prod.fst measurable_fst :=
    ⟨_, rfl⟩
  have hκ'a : ∀ u : Atom X × Ω, κ' u = N u.2 + Measure.dirac u.1 := fun u => by
    rw [hκ', add_apply, Kernel.comap_apply, Kernel.deterministic_apply]
  have : IsSFiniteKernel κ' := by rw [hκ']; infer_instance
  have hF2 : Measurable fun u : Atom X × Ω =>
      G u.1 (N u.2 + Measure.dirac u.1) * compInt G μ (N u.2 + Measure.dirac u.1) := by
    have h := measurable_compInt_kernel (μ := μ) κ' hG
    simp only [hκ'a] at h
    exact (measurable_comp_kernel_dirac hG).mul h
  have e3 : ∫ ω, J ω * ∫ p, G p (N ω) ∂(N ω) ∂P
      = ∫ p, ∫ ω, G p (N ω + Measure.dirac p) * compInt G μ (N ω + Measure.dirac p) ∂P ∂μ := by
    have e : ∀ ω, J ω * ∫ p, G p (N ω) ∂(N ω) = ∫ p, G p (N ω) * compInt G μ (N ω) ∂(N ω) :=
      fun ω => by rw [integral_mul_const, mul_comm]
    simp_rw [e]
    have hF1 : Measurable fun u : Atom X × Ω => G u.1 (N u.2) * compInt G μ (N u.2) :=
      (measurable_comp_kernel hG).mul ((measurable_compInt_kernel N hG).comp measurable_snd)
    refine integral_integral_mecke (F := fun p m => G p m * compInt G μ m) hM hF1 hF2
      (fun p m hp => by rw [hGS₀ p m (hSS p hp), zero_mul]) ?_
    refine ne_top_of_le_ne_top hY2 (lintegral_mono fun ω => ?_)
    simp_rw [eNorm_mul]
    have hmω : Measurable fun y => ‖G y (N ω)‖ₑ :=
      (hG.comp (measurable_id.prodMk measurable_const)).eNorm
    rw [lintegral_mul_const _ hmω]
    refine mul_le_mul' ?_ (hJY ω)
    refine ((lintegral_mono fun p => enorm_le_indicator hGb hGS₀ p (N ω)).trans
      (le_of_eq (lintegral_indicator_const hS₀ _))).trans ?_
    exact mul_le_mul' le_rfl le_self_add
  -- step 4: the term of each atom
  have hAm2 : ∀ p, Measurable fun ω => G p (N ω) :=
    fun p => (measurable_comp_kernel (N := N) hG).comp (measurable_const.prodMk measurable_id)
  have e4 : ∀ p, ∫ ω, G p (N ω + Measure.dirac p) * compInt G μ (N ω + Measure.dirac p) ∂P
      = ∫ ω, G p (N ω) * J ω ∂P + ∫ ω, G p (N ω) ^ 2 ∂P := by
    intro p
    have hae : (fun ω => G p (N ω + Measure.dirac p) * compInt G μ (N ω + Measure.dirac p))
        =ᵐ[P] fun ω => (G p (N ω) * J ω + G p (N ω) ^ 2)
          + G p (N ω) * compInt (addAtom G p) μ (N ω) := by
      filter_upwards [hNS] with ω hω
      rw [hpred p p _ le_rfl, compInt_add_dirac hG hGb hGS₀ hS₀ hμ₀ hpred p (N ω) hω]
      ring
    -- the added atom does not contribute on average
    have hL : Measurable (uncurry fun y m => G p m * addAtom G p y m) := by
      have h1 : Measurable fun u : Atom X × Measure (Atom X) => G p u.2 :=
        hG.comp (measurable_const.prodMk measurable_snd)
      have h2 : Measurable fun u : Atom X × Measure (Atom X) => G u.1 (u.2 + Measure.dirac p) :=
        hG.comp (measurable_fst.prodMk (measurable_snd.add_const _))
      exact h1.mul (h2.sub hG)
    have hLb : ∀ y m, ‖G p m * addAtom G p y m‖ₑ ≤ K * S₀.indicator (fun _ => 2 * K) y := by
      intro y m
      rw [eNorm_mul]
      refine mul_le_mul' (hGK p m) ?_
      by_cases hy : y ∈ S₀
      · rw [indicator_of_mem hy, addAtom, two_mul]
        exact eNorm_sub_le.trans (add_le_add (hGK _ _) (hGK _ _))
      · rw [indicator_of_notMem hy, addAtom, hGS₀ y _ hy, hGS₀ y _ hy, sub_zero, eNorm_zero]
    have hzero : ∫ ω, G p (N ω) * compInt (addAtom G p) μ (N ω) ∂P = 0 := by
      have e : ∀ ω, G p (N ω) * compInt (addAtom G p) μ (N ω)
          = compInt (fun y m => G p m * addAtom G p y m) μ (N ω) := fun ω => by
        unfold compInt
        rw [mul_sub, integral_const_mul, integral_const_mul]
      simp_rw [e]
      refine integral_compInt_eq_zero hM hL (fun y m hy => ?_)
        (isPredictableFun_mul_addAtom hpred p) ?_
      · rw [addAtom, hGS₀ y _ (hSS y hy), hGS₀ y _ (hSS y hy), sub_zero, mul_zero]
      · refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, K * (2 * K * μ S₀) ∂P) (by
          rw [lintegral_const]; finiteness) (lintegral_mono fun ω => ?_)
        refine (lintegral_mono fun y => hLb y _).trans (le_of_eq ?_)
        rw [lintegral_const_mul _ (measurable_const.indicator hS₀), lintegral_indicator_const hS₀]
    have i1 : Integrable (fun ω => G p (N ω) * J ω) P :=
      integrable_of_lintegral_enorm_le ((hAm2 p).mul hJm).aestronglyMeasurable
        (C := K * ∫⁻ ω, Y ω ∂P) (by finiteness)
        (by rw [← lintegral_const_mul _ hYm]
            exact lintegral_mono fun ω => by rw [eNorm_mul]; exact mul_le_mul' (hGK _ _) (hJY ω))
    have i2 : Integrable (fun ω => G p (N ω) ^ 2) P :=
      integrable_of_lintegral_enorm_le ((hAm2 p).pow_const 2).aestronglyMeasurable
        (C := ∫⁻ _ : Ω, K * K ∂P) (by rw [lintegral_const]; finiteness)
        (lintegral_mono fun ω => by rw [eNorm_pow, sq]; exact mul_le_mul' (hGK _ _) (hGK _ _))
    have hDm : Measurable fun ω => compInt (addAtom G p) μ (N ω) := by
      have hA : Measurable (uncurry (addAtom G p)) :=
        (hG.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hG
      exact measurable_compInt_kernel N hA
    have i3 : Integrable (fun ω => G p (N ω) * compInt (addAtom G p) μ (N ω)) P := by
      refine integrable_of_lintegral_enorm_le ((hAm2 p).mul hDm).aestronglyMeasurable
        (C := 2 * K * ∫⁻ ω, Y ω ∂P) (by finiteness) ?_
      rw [← lintegral_const_mul _ hYm]
      refine lintegral_mono fun ω => ?_
      have hA : Measurable (uncurry (addAtom G p)) :=
        (hG.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hG
      have hbound := enorm_integral_le_count (G := addAtom G p) (M := 2 * M) hA
        (fun y m => (abs_sub _ _).trans (by linarith [hGb y (m + Measure.dirac p), hGb y m]))
        (fun y m hy => by
          show G y (m + Measure.dirac p) - G y m = 0
          rw [hGS₀ y _ hy, hGS₀ y _ hy, sub_zero]) hS₀
      have hD : ‖compInt (addAtom G p) μ (N ω)‖ₑ ≤ 2 * Y ω := by
        unfold compInt
        refine eNorm_sub_le.trans ?_
        have h1 := hbound (N ω) (N ω)
        have h2 := hbound (N ω) μ
        have hK2 : ENNReal.ofReal (2 * M) ≤ 2 * K := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp [hK]
        calc ‖∫ y, addAtom G p y (N ω) ∂(N ω)‖ₑ + ‖∫ y, addAtom G p y (N ω) ∂μ‖ₑ
            ≤ ENNReal.ofReal (2 * M) * N ω S₀ + ENNReal.ofReal (2 * M) * μ S₀ := add_le_add h1 h2
          _ ≤ 2 * K * N ω S₀ + 2 * K * μ S₀ :=
              add_le_add (mul_le_mul' hK2 le_rfl) (mul_le_mul' hK2 le_rfl)
          _ = 2 * Y ω := by simp only [hY]; ring
      rw [eNorm_mul]
      calc ‖G p (N ω)‖ₑ * ‖compInt (addAtom G p) μ (N ω)‖ₑ ≤ K * (2 * Y ω) :=
            mul_le_mul' (hGK _ _) hD
        _ = 2 * K * Y ω := by ring
    have i12 : Integrable (fun ω => G p (N ω) * J ω + G p (N ω) ^ 2) P := i1.add i2
    rw [integral_congr_ae hae, integral_add i12 i3, integral_add i1 i2, hzero, add_zero]
  -- step 5
  have ia : Integrable (fun p => ∫ ω, G p (N ω) * J ω ∂P) μ := by
    have hm : Measurable fun p => ∫ ω, G p (N ω) * J ω ∂P := by
      have h := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const (Atom X) P)
        (f := fun p ω => G p (N ω) * J ω) hGJm.stronglyMeasurable
      simp only [Kernel.const_apply] at h
      exact h.measurable
    refine integrable_of_lintegral_enorm_le hm.aestronglyMeasurable
      (C := K * (∫⁻ ω, Y ω ∂P) * μ S₀) (by finiteness) ?_
    rw [← lintegral_indicator_const hS₀]
    refine lintegral_mono fun p => (eNorm_integral_le_lintegral_eNorm _).trans ?_
    by_cases hp : p ∈ S₀
    · rw [indicator_of_mem hp, ← lintegral_const_mul _ hYm]
      exact lintegral_mono fun ω => by rw [eNorm_mul]; exact mul_le_mul' (hGK _ _) (hJY ω)
    · rw [indicator_of_notMem hp]
      simp [hGS₀ p _ hp]
  have hG2m : Measurable fun u : Atom X × Ω => G u.1 (N u.2) ^ 2 :=
    (measurable_comp_kernel hG).pow_const 2
  have ib : Integrable (fun p => ∫ ω, G p (N ω) ^ 2 ∂P) μ := by
    have hm : Measurable fun p => ∫ ω, G p (N ω) ^ 2 ∂P := by
      have h := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const (Atom X) P)
        (f := fun p ω => G p (N ω) ^ 2) hG2m.stronglyMeasurable
      simp only [Kernel.const_apply] at h
      exact h.measurable
    refine integrable_of_lintegral_enorm_le hm.aestronglyMeasurable
      (C := K * K * P univ * μ S₀) (by finiteness) ?_
    rw [← lintegral_indicator_const hS₀]
    refine lintegral_mono fun p => (eNorm_integral_le_lintegral_eNorm _).trans ?_
    by_cases hp : p ∈ S₀
    · rw [indicator_of_mem hp, ← lintegral_const]
      exact lintegral_mono fun ω => by rw [eNorm_pow, sq]; exact mul_le_mul' (hGK _ _) (hGK _ _)
    · rw [indicator_of_notMem hp]
      simp [hGS₀ p _ hp]
  have iswap : Integrable (uncurry fun p ω => G p (N ω) ^ 2) (μ.prod P) := by
    refine integrable_of_lintegral_enorm_le hG2m.aestronglyMeasurable
      (C := K * K * P univ * μ S₀) (by finiteness) ?_
    show ∫⁻ a, ‖G a.1 (N a.2) ^ 2‖ₑ ∂(μ.prod P) ≤ _
    rw [lintegral_prod _ hG2m.eNorm.aemeasurable, ← lintegral_indicator_const hS₀]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ S₀
    · rw [indicator_of_mem hp, ← lintegral_const]
      exact lintegral_mono fun ω => by rw [eNorm_pow, sq]; exact mul_le_mul' (hGK _ _) (hGK _ _)
    · rw [indicator_of_notMem hp]
      simp [hGS₀ p _ hp]
  rw [e1, e3, e2, integral_congr_ae (Filter.Eventually.of_forall e4), integral_add ia ib,
    add_sub_cancel_left, integral_integral_swap iswap]


end Isometry

/-! ### Two integrals in the level `t` -/

section Levels

lemma rpow_identity {g q : ℝ} (hg : 0 < g) :
    (2 * g) ^ (q - 2) * g ^ 2 = 2 ^ (q - 2) * g ^ q ∧ (2 * g) ^ (q - 1) * g = 2 ^ (q - 1) * g ^ q := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.mul_rpow h2 hg.le, Real.mul_rpow h2 hg.le]
  constructor
  · have e : g ^ q = g ^ (q - 2) * g ^ (2 : ℝ) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    rw [e, Real.rpow_two]
    ring
  · have e : g ^ q = g ^ (q - 1) * g ^ (1 : ℝ) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    rw [e, Real.rpow_one]
    ring

/-- `∫_{t ≥ 2g} (4 g² / t²) t^{q-1} dt = 2^q g^q / (2 - q)`. -/
lemma lintegral_level_lo {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) {g : ℝ} (hg : 0 ≤ g) :
    ∫⁻ t in Ioi 0, (if g ≤ t / 2 then ENNReal.ofReal (4 * g ^ 2 / t ^ 2) else 0)
        * ENNReal.ofReal (t ^ (q - 1))
      = ENNReal.ofReal (2 ^ q / (2 - q) * g ^ q) := by
  rcases hg.eq_or_lt with h0 | hgp
  · subst h0
    simp [Real.zero_rpow (by linarith : q ≠ 0)]
  have e : ∀ t ∈ Ioi (0 : ℝ), (if g ≤ t / 2 then ENNReal.ofReal (4 * g ^ 2 / t ^ 2) else 0)
      * ENNReal.ofReal (t ^ (q - 1))
      = (Ici (2 * g)).indicator (fun t => ENNReal.ofReal (4 * g ^ 2 * t ^ (q - 3))) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    by_cases h : g ≤ t / 2
    · have h' : t ∈ Ici (2 * g) := by simp only [mem_Ici]; linarith
      rw [ite_eq_left h, indicator_of_mem h', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : t ^ (q - 1) = t ^ (q - 3) * t ^ (2 : ℝ) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [e1, Real.rpow_two]
      field_simp
    · have h' : t ∉ Ici (2 * g) := by simp only [mem_Ici, not_le]; linarith
      rw [ite_eq_right h, indicator_of_notMem h', zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (fun t (ht : t ∈ Ici (2 * g)) => show t ∈ Ioi (0 : ℝ) from
      lt_of_lt_of_le (by linarith : (0 : ℝ) < 2 * g) ht),
    setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hlt : q - 3 < -1 := by linarith
  have hc : 0 < 2 * g := by linarith
  have hint : IntegrableOn (fun t : ℝ => 4 * g ^ 2 * t ^ (q - 3)) (Ioi (2 * g)) :=
    (integrableOn_Ioi_rpow_of_lt hlt hc).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun t ht => by
      have : (0 : ℝ) < t := lt_trans hc ht
      positivity)), integral_const_mul, integral_Ioi_rpow_of_lt hlt hc]
  congr 1
  have h1 := (rpow_identity (q := q) hgp).1
  have h3 : q - 3 + 1 = q - 2 := by ring
  rw [h3]
  have h4 : (2 : ℝ) ^ q = 2 ^ (q - 2) * 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h6 : 2 - q ≠ 0 := by linarith
  have h7 : -(2 * g) ^ (q - 2) / (q - 2) = (2 * g) ^ (q - 2) / (2 - q) := by
    rw [neg_div, ← div_neg, neg_sub]
  rw [h7, h4]
  calc 4 * g ^ 2 * ((2 * g) ^ (q - 2) / (2 - q)) = ((2 * g) ^ (q - 2) * g ^ 2) * 4 / (2 - q) := by
        ring
    _ = 2 ^ (q - 2) * 4 / (2 - q) * g ^ q := by rw [h1]; ring

/-- `∫_{0 < t < 2g} (4 g / t) t^{q-1} dt = 2^{q+1} g^q / (q - 1)`. -/
lemma lintegral_level_hi {q : ℝ} (hq1 : 1 < q) {g : ℝ} (hg : 0 ≤ g) :
    ∫⁻ t in Ioi 0, (if g ≤ t / 2 then 0 else ENNReal.ofReal (4 * g / t))
        * ENNReal.ofReal (t ^ (q - 1))
      = ENNReal.ofReal (2 ^ (q + 1) / (q - 1) * g ^ q) := by
  rcases hg.eq_or_lt with h0 | hgp
  · subst h0
    have e : ∀ t ∈ Ioi (0 : ℝ), (if (0 : ℝ) ≤ t / 2 then 0 else ENNReal.ofReal (4 * 0 / t))
        * ENNReal.ofReal (t ^ (q - 1)) = 0 := fun t ht => by
      have : (0 : ℝ) ≤ t / 2 := by have : (0 : ℝ) < t := ht; positivity
      rw [ite_eq_left this, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_zero,
      Real.zero_rpow (by linarith : q ≠ 0), mul_zero, ENNReal.ofReal_zero]
  have e : ∀ t ∈ Ioi (0 : ℝ), (if g ≤ t / 2 then 0 else ENNReal.ofReal (4 * g / t))
      * ENNReal.ofReal (t ^ (q - 1))
      = (Ioo 0 (2 * g)).indicator (fun t => ENNReal.ofReal (4 * g * t ^ (q - 2))) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    by_cases h : g ≤ t / 2
    · have h' : t ∉ Ioo 0 (2 * g) := fun h'' => by linarith [h''.2]
      rw [ite_eq_left h, indicator_of_notMem h', zero_mul]
    · have h' : t ∈ Ioo 0 (2 * g) := ⟨ht0, by linarith⟩
      rw [ite_eq_right h, indicator_of_mem h', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : t ^ (q - 1) = t ^ (q - 2) * t ^ (1 : ℝ) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [e1, Real.rpow_one]
      field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (fun t (ht : t ∈ Ioo 0 (2 * g)) => show t ∈ Ioi (0 : ℝ) from ht.1),
    setLIntegral_congr Ioo_ae_eq_Ioc]
  have hgt : -1 < q - 2 := by linarith
  have hc : 0 < 2 * g := by linarith
  have hint : IntegrableOn (fun t : ℝ => 4 * g * t ^ (q - 2)) (Ioc 0 (2 * g)) :=
    ((intervalIntegral.intervalIntegrable_rpow' hgt).const_mul _).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun t ht => by
      have : (0 : ℝ) < t := ht.1
      positivity)), integral_const_mul, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (Or.inl hgt), Real.zero_rpow (by linarith : q - 2 + 1 ≠ 0)]
  congr 1
  have h1 := (rpow_identity (q := q) hgp).2
  have h3 : q - 2 + 1 = q - 1 := by ring
  rw [h3]
  have h4 : (2 : ℝ) ^ (q + 1) = 2 ^ (q - 1) * 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [h4, sub_zero]
  calc 4 * g * ((2 * g) ^ (q - 1) / (q - 1)) = ((2 * g) ^ (q - 1) * g) * 4 / (q - 1) := by ring
    _ = 2 ^ (q - 1) * 4 / (q - 1) * g ^ q := by rw [h1]; ring

end Levels

/-! ### The `L²` identity in `[0, ∞]` -/

section IsometryLintegral

variable [IsFiniteMeasure P] [SFinite μ] {S S₀ : Set (Atom X)}

omit [IsSFiniteKernel N] [SFinite μ] in
/-- `E[J(G)²] < ∞` for a bounded `G` that vanishes outside `S₀`. -/
lemma lintegral_compInt_sq_ne_top (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀)
    (h₀ : S₀ ⊆ S) (hμ₀ : μ S₀ ≠ ∞) {G : Atom X → Measure (Atom X) → ℝ}
    (hG : Measurable (uncurry G)) {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M)
    (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0) :
    ∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ 2 ∂P ≠ ∞ := by
  have hb := enorm_integral_le_count hG hGb hGS₀ hS₀
  have hcm : Measurable fun ω => N ω S₀ := (Measure.measurable_coe hS₀).comp N.measurable
  set K := ENNReal.ofReal M with hK
  have hK' : K ≠ ∞ := by simp [hK]
  have hP : P univ ≠ ∞ := measure_ne_top _ _
  have hJb : ∀ m, ‖compInt G μ m‖ₑ ≤ K * (m S₀ + μ S₀) := fun m => by
    unfold compInt
    rw [mul_add]
    exact eNorm_sub_le.trans (add_le_add (hb m m) (hb m μ))
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (K * (N ω S₀ + μ S₀)) * (K * (N ω S₀ + μ S₀)) ∂P) ?_
    (lintegral_mono fun ω => by rw [sq]; exact mul_le_mul' (hJb _) (hJb _))
  have e : ∀ ω, (K * (N ω S₀ + μ S₀)) * (K * (N ω S₀ + μ S₀)) = K * K * (N ω S₀ * N ω S₀)
      + (2 * K * K * μ S₀) * N ω S₀ + K * K * μ S₀ * μ S₀ := fun ω => by ring
  simp_rw [e]
  have hsq : Measurable fun ω => N ω S₀ * N ω S₀ := hcm.mul hcm
  have hsq' : Measurable fun ω => K * K * (N ω S₀ * N ω S₀) := hsq.const_mul _
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hsq',
    lintegral_const_mul _ hsq, lintegral_const_mul _ hcm,
    lintegral_count_sq_on hM hS₀ h₀, lintegral_count_on hM hS₀ h₀, lintegral_const]
  finiteness

/-- **`L²` identity.**  `E[J(G)²] = E ∫ G² dμ`, in `[0, ∞]`. -/
theorem lintegral_compInt_sq (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀) (h₀ : S₀ ⊆ S)
    (hμ₀ : μ S₀ ≠ ∞) {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    {M : ℝ} (hGb : ∀ p m, |G p m| ≤ M) (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0)
    (hpred : IsPredictableFun G) :
    ∫⁻ ω, ENNReal.ofReal (compInt G μ (N ω) ^ 2) ∂P
      = ∫⁻ ω, ∫⁻ p, ENNReal.ofReal (G p (N ω) ^ 2) ∂μ ∂P := by
  have hJm : Measurable fun ω => compInt G μ (N ω) := measurable_compInt_kernel N hG
  have hJ2 : Integrable (fun ω => compInt G μ (N ω) ^ 2) P := by
    refine ⟨(hJm.pow_const 2).aestronglyMeasurable, ?_⟩
    show ∫⁻ ω, ‖compInt G μ (N ω) ^ 2‖ₑ ∂P < ∞
    simp_rw [eNorm_pow]
    exact (lintegral_compInt_sq_ne_top hM hS₀ h₀ hμ₀ hG hGb hGS₀).lt_top
  have hK : ∀ p m, G p m ^ 2 ≤ M ^ 2 := fun p m => by
    have h := hGb p m
    nlinarith [abs_nonneg (G p m), sq_abs (G p m)]
  have hinner : ∀ ω, Integrable (fun p => G p (N ω) ^ 2) μ := fun ω => by
    have h := integrable_of_bounded (M := M ^ 2) (G := fun p m => G p m ^ 2) (hG.pow_const 2)
      (fun p m => by rw [abs_of_nonneg (sq_nonneg _)]; exact hK p m)
      (fun p m hp => by rw [hGS₀ p m hp]; ring) hS₀ (N ω) μ hμ₀
    exact h
  have hGNm : Measurable (uncurry fun (ω : Ω) (p : Atom X) => G p (N ω) ^ 2) :=
    ((measurable_comp_kernel (N := N) hG).comp measurable_swap).pow_const 2
  have houter : Integrable (fun ω => ∫ p, G p (N ω) ^ 2 ∂μ) P := by
    have hm := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const Ω μ)
      hGNm.stronglyMeasurable
    simp only [Kernel.const_apply] at hm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    show ∫⁻ ω, ‖∫ p, G p (N ω) ^ 2 ∂μ‖ₑ ∂P < ∞
    refine lt_of_le_of_lt (b := ∫⁻ _ : Ω, ENNReal.ofReal (M ^ 2) * μ S₀ ∂P)
      (lintegral_mono fun ω => (eNorm_integral_le_lintegral_eNorm _).trans ?_) ?_
    · rw [← lintegral_indicator_const hS₀]
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ S₀
      · rw [indicator_of_mem hp, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hK _ _)
      · rw [indicator_of_notMem hp, hGS₀ p _ hp]
        simp
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ₀.lt_top)
        (measure_lt_top _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hJ2 (Filter.Eventually.of_forall fun ω => sq_nonneg _),
    integral_compInt_sq hM hS₀ h₀ hμ₀ hG hGb hGS₀ hpred,
    ofReal_integral_eq_lintegral_ofReal houter
      (Filter.Eventually.of_forall fun ω => integral_nonneg fun p => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hinner ω)
    (Filter.Eventually.of_forall fun p => sq_nonneg _)

end IsometryLintegral

/-! ### The `Lᵖ` inequality, `1 < p < 2` -/

section Lp

variable [IsFiniteMeasure P] [SFinite μ] {S S₀ : Set (Atom X)}

/-- The part of `G` with `|G| ≤ c`. -/
noncomputable def lowPart (G : Atom X → Measure (Atom X) → ℝ) (c : ℝ) : Atom X → Measure (Atom X) → ℝ :=
  fun p m => if |G p m| ≤ c then G p m else 0

/-- The part of `G` with `|G| > c`. -/
noncomputable def highPart (G : Atom X → Measure (Atom X) → ℝ) (c : ℝ) : Atom X → Measure (Atom X) → ℝ :=
  fun p m => if |G p m| ≤ c then 0 else G p m

omit [IsFiniteMeasure P] [SFinite μ] in
lemma measurable_lowPart {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (c : ℝ) : Measurable (uncurry (lowPart G c)) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hG) measurable_const) hG
    measurable_const

omit [IsFiniteMeasure P] [SFinite μ] in
lemma measurable_highPart {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (c : ℝ) : Measurable (uncurry (highPart G c)) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hG) measurable_const)
    measurable_const hG

omit [IsFiniteMeasure P] [SFinite μ] in
lemma isPredictableFun_lowPart {G : Atom X → Measure (Atom X) → ℝ} (hpred : IsPredictableFun G)
    (c : ℝ) : IsPredictableFun (lowPart G c) := fun p x m h => by
  simp only [lowPart, hpred p x m h]

omit [IsFiniteMeasure P] [SFinite μ] in
lemma isPredictableFun_highPart {G : Atom X → Measure (Atom X) → ℝ} (hpred : IsPredictableFun G)
    (c : ℝ) : IsPredictableFun (highPart G c) := fun p x m h => by
  simp only [highPart, hpred p x m h]

omit [IsFiniteMeasure P] [SFinite μ] in
lemma compInt_low_add_high {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (c : ℝ) (m : Measure (Atom X)) (h1 : Integrable (fun p => G p m) m)
    (h2 : Integrable (fun p => G p m) μ) :
    compInt G μ m = compInt (lowPart G c) μ m + compInt (highPart G c) μ m := by
  have hlm : Measurable fun p => lowPart G c p m :=
    (measurable_lowPart hG c).comp (measurable_id.prodMk measurable_const)
  have hhm : Measurable fun p => highPart G c p m :=
    (measurable_highPart hG c).comp (measurable_id.prodMk measurable_const)
  have bl : ∀ p, ‖lowPart G c p m‖ ≤ ‖G p m‖ := fun p => by
    unfold lowPart; split_ifs <;> simp
  have bh : ∀ p, ‖highPart G c p m‖ ≤ ‖G p m‖ := fun p => by
    unfold highPart; split_ifs <;> simp
  have il : ∀ ν : Measure (Atom X), Integrable (fun p => G p m) ν →
      Integrable (fun p => lowPart G c p m) ν := fun ν h =>
    h.mono hlm.aestronglyMeasurable (Filter.Eventually.of_forall bl)
  have ih : ∀ ν : Measure (Atom X), Integrable (fun p => G p m) ν →
      Integrable (fun p => highPart G c p m) ν := fun ν h =>
    h.mono hhm.aestronglyMeasurable (Filter.Eventually.of_forall bh)
  have e : ∀ p, G p m = lowPart G c p m + highPart G c p m := fun p => by
    unfold lowPart highPart; split_ifs <;> ring
  unfold compInt
  rw [integral_congr_ae (Filter.Eventually.of_forall e : (fun p => G p m) =ᵐ[m] _),
    integral_congr_ae (Filter.Eventually.of_forall e : (fun p => G p m) =ᵐ[μ] _),
    integral_add (il m h1) (ih m h1), integral_add (il μ h2) (ih μ h2)]
  ring

/-- **Tail bound.**  For `t > 0`,
`P(|J(G)| > t) ≤ E ∫ ψ_t(|G|) dμ`, with `ψ_t(g) = 4g²/t²` for `g ≤ t/2` and `4g/t` otherwise. -/
theorem measure_lt_abs_compInt_le (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀) (h₀ : S₀ ⊆ S)
    (hμ₀ : μ S₀ ≠ ∞) {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0) (hpred : IsPredictableFun G)
    (hint : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P ≠ ∞) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |compInt G μ (N ω)|}
      ≤ ∫⁻ ω, ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then ENNReal.ofReal (4 * |G p (N ω)| ^ 2 / t ^ 2)
          else 0) ∂μ ∂P
        + ∫⁻ ω, ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then 0 else ENNReal.ofReal (4 * |G p (N ω)| / t))
          ∂μ ∂P := by
  set c := t / 2 with hcdef
  have hc : 0 < c := by positivity
  have hSS : ∀ p, p ∉ S → p ∉ S₀ := fun p hp h => hp (h₀ h)
  -- integrability for almost every configuration
  have hmk : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P := by
    rw [hM.mecke (fun p m => ‖G p m‖ₑ) (fun p m hp => by rw [hGS₀ p m (hSS p hp)]; simp)
      (measurable_comp_kernel hG).eNorm (measurable_comp_kernel_dirac hG).eNorm]
    simp_rw [hpred _ _ _ le_rfl]
    have hm : Measurable (uncurry fun (p : Atom X) (ω : Ω) => ‖G p (N ω)‖ₑ) :=
      (measurable_comp_kernel (N := N) hG).eNorm
    exact lintegral_lintegral_swap hm.aemeasurable
  have hm1 : Measurable fun ω => ∫⁻ p, ‖G p (N ω)‖ₑ ∂(N ω) :=
    ((measurable_comp_kernel (N := N) hG).comp measurable_swap).eNorm.lintegral_kernel_prod_right'
  have hm2 : Measurable fun ω => ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ :=
    ((measurable_comp_kernel (N := N) hG).comp measurable_swap).eNorm.lintegral_prod_right'
  have hsplit : ∀ᵐ ω ∂P, compInt G μ (N ω)
      = compInt (lowPart G c) μ (N ω) + compInt (highPart G c) μ (N ω) := by
    filter_upwards [ae_lt_top hm1 (by rw [hmk]; exact hint), ae_lt_top hm2 hint] with ω h1 h2
    have hGm : Measurable fun p => G p (N ω) := hG.comp (measurable_id.prodMk measurable_const)
    exact compInt_low_add_high hG c (N ω) ⟨hGm.aestronglyMeasurable, h1⟩
      ⟨hGm.aestronglyMeasurable, h2⟩
  have hlb : ∀ p m, |lowPart G c p m| ≤ c := fun p m => by
    unfold lowPart; split_ifs with h
    · exact h
    · simp [hc.le]
  have hlS : ∀ p m, p ∉ S₀ → lowPart G c p m = 0 := fun p m hp => by
    simp [lowPart, hGS₀ p m hp]
  have hhS : ∀ p m, p ∉ S₀ → highPart G c p m = 0 := fun p m hp => by
    simp [highPart, hGS₀ p m hp]
  have hJlo : Measurable fun ω => compInt (lowPart G c) μ (N ω) :=
    measurable_compInt_kernel N (measurable_lowPart hG c)
  have hJhi : Measurable fun ω => compInt (highPart G c) μ (N ω) :=
    measurable_compInt_kernel N (measurable_highPart hG c)
  -- the event
  have hsub : {ω | t < |compInt G μ (N ω)|}
      ≤ᵐ[P] ({ω | c ≤ |compInt (lowPart G c) μ (N ω)|}
        ∪ {ω | c ≤ |compInt (highPart G c) μ (N ω)|} : Set Ω) := by
    filter_upwards [hsplit] with ω hω hA
    by_contra hB
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hB
    have hA' : t < |compInt G μ (N ω)| := hA
    rw [hω] at hA'
    have := abs_add_le (compInt (lowPart G c) μ (N ω)) (compInt (highPart G c) μ (N ω))
    linarith [hB.1, hB.2]
  -- the low part, by the `L²` identity
  have hA : P {ω | c ≤ |compInt (lowPart G c) μ (N ω)|}
      ≤ ∫⁻ ω, ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then ENNReal.ofReal (4 * |G p (N ω)| ^ 2 / t ^ 2)
          else 0) ∂μ ∂P := by
    have hc2 : ENNReal.ofReal (c ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc P {ω | c ≤ |compInt (lowPart G c) μ (N ω)|}
        ≤ P {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal (compInt (lowPart G c) μ (N ω) ^ 2)} :=
          measure_mono fun ω hω => by
            have hω' : c ≤ |compInt (lowPart G c) μ (N ω)| := hω
            show ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal (compInt (lowPart G c) μ (N ω) ^ 2)
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs (compInt (lowPart G c) μ (N ω))]
            exact pow_le_pow_left₀ hc.le hω' 2
      _ ≤ (∫⁻ ω, ENNReal.ofReal (compInt (lowPart G c) μ (N ω) ^ 2) ∂P) / ENNReal.ofReal (c ^ 2) :=
          meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp (hJlo.pow_const 2)).aemeasurable
            hc2 ENNReal.ofReal_ne_top
      _ = ∫⁻ ω, ∫⁻ p, ENNReal.ofReal (lowPart G c p (N ω) ^ 2) * (ENNReal.ofReal (c ^ 2))⁻¹
            ∂μ ∂P := by
          rw [lintegral_compInt_sq hM hS₀ h₀ hμ₀ (measurable_lowPart hG c) hlb hlS
            (isPredictableFun_lowPart hpred c), div_eq_mul_inv,
            ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hc2)]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hc2)]
      _ = _ := by
          refine lintegral_congr fun ω => lintegral_congr fun p => ?_
          unfold lowPart
          split_ifs with h
          · rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            rw [← sq_abs (G p (N ω)), hcdef]
            field_simp
            ring
          · simp
  -- the high part, by the `L¹` bound
  have hB : P {ω | c ≤ |compInt (highPart G c) μ (N ω)|}
      ≤ ∫⁻ ω, ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then 0 else ENNReal.ofReal (4 * |G p (N ω)| / t))
          ∂μ ∂P := by
    have hc1 : ENNReal.ofReal c ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hc
    have hinv : (ENNReal.ofReal c)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hc1
    calc P {ω | c ≤ |compInt (highPart G c) μ (N ω)|}
        ≤ P {ω | ENNReal.ofReal c ≤ ‖compInt (highPart G c) μ (N ω)‖ₑ} :=
          measure_mono fun ω hω => by
            have hω' : c ≤ |compInt (highPart G c) μ (N ω)| := hω
            show ENNReal.ofReal c ≤ ‖compInt (highPart G c) μ (N ω)‖ₑ
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal hω'
      _ ≤ (∫⁻ ω, ‖compInt (highPart G c) μ (N ω)‖ₑ ∂P) / ENNReal.ofReal c :=
          meas_ge_le_lintegral_div hJhi.eNorm.aemeasurable hc1 ENNReal.ofReal_ne_top
      _ ≤ (2 * ∫⁻ ω, ∫⁻ p, ‖highPart G c p (N ω)‖ₑ ∂μ ∂P) / ENNReal.ofReal c :=
          ENNReal.div_le_div_right (lintegral_compInt_le hM
            (measurable_highPart hG c) (fun p m hp => hhS p m (hSS p hp))
            (isPredictableFun_highPart hpred c)) _
      _ = ∫⁻ ω, ∫⁻ p, ‖highPart G c p (N ω)‖ₑ * (2 * (ENNReal.ofReal c)⁻¹) ∂μ ∂P := by
          rw [div_eq_mul_inv, mul_comm 2, mul_assoc,
            ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by simp) hinv)]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by simp) hinv)]
      _ = _ := by
          refine lintegral_congr fun ω => lintegral_congr fun p => ?_
          unfold highPart
          split_ifs with h
          · simp
          · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_inv_of_pos hc,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (abs_nonneg _)]
            congr 1
            rw [hcdef]
            field_simp
            ring
  calc P {ω | t < |compInt G μ (N ω)|}
      ≤ P ({ω | c ≤ |compInt (lowPart G c) μ (N ω)|}
          ∪ {ω | c ≤ |compInt (highPart G c) μ (N ω)|}) := measure_mono_ae hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hA hB)

/-- The function `ψ_t(g)` of the tail bound. -/
noncomputable def tailFun (t g : ℝ) : ℝ≥0∞ :=
  if g ≤ t / 2 then ENNReal.ofReal (4 * g ^ 2 / t ^ 2) else ENNReal.ofReal (4 * g / t)

omit [IsFiniteMeasure P] [SFinite μ] in
lemma measurable_tailFun : Measurable fun u : ℝ × ℝ => tailFun u.1 u.2 := by
  unfold tailFun
  refine Measurable.ite (measurableSet_le measurable_snd (measurable_fst.div_const 2)) ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (by fun_prop)
  · exact ENNReal.measurable_ofReal.comp (by fun_prop)

omit [IsFiniteMeasure P] [SFinite μ] in
/-- `∫_0^∞ ψ_t(g) t^{q-1} dt = C_q g^q`. -/
lemma lintegral_tailFun {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) {g : ℝ} (hg : 0 ≤ g) :
    ∫⁻ t in Ioi 0, tailFun t g * ENNReal.ofReal (t ^ (q - 1))
      = ENNReal.ofReal ((2 ^ q / (2 - q) + 2 ^ (q + 1) / (q - 1)) * g ^ q) := by
  have e : ∀ t, tailFun t g * ENNReal.ofReal (t ^ (q - 1))
      = (if g ≤ t / 2 then ENNReal.ofReal (4 * g ^ 2 / t ^ 2) else 0) * ENNReal.ofReal (t ^ (q - 1))
        + (if g ≤ t / 2 then 0 else ENNReal.ofReal (4 * g / t)) * ENNReal.ofReal (t ^ (q - 1)) :=
    fun t => by unfold tailFun; split_ifs <;> simp
  have hm : Measurable fun t : ℝ =>
      (if g ≤ t / 2 then ENNReal.ofReal (4 * g ^ 2 / t ^ 2) else 0) * ENNReal.ofReal (t ^ (q - 1)) :=
    (Measurable.ite (measurableSet_le measurable_const (measurable_id.div_const 2))
      (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  simp_rw [e]
  rw [lintegral_add_left hm, lintegral_level_lo hq1 hq2 hg, lintegral_level_hi hq1 hg,
    ← ENNReal.ofReal_add (by positivity) (by
      have : (0 : ℝ) < q - 1 := by linarith
      positivity), add_mul]

/-- **`Lᵖ` inequality for compensated integrals, `1 < p < 2`.**  For a predictable `G` that
vanishes outside a set `S₀ ⊆ S` of finite intensity, with `E ∫ |G| dμ < ∞`:
`E|J(G)|^p ≤ p (2^p/(2-p) + 2^{p+1}/(p-1)) E ∫ |G|^p dμ`. -/
theorem lintegral_compInt_rpow_le (hM : MeckeOn S N P μ) (hS₀ : MeasurableSet S₀) (h₀ : S₀ ⊆ S)
    (hμ₀ : μ S₀ ≠ ∞) {G : Atom X → Measure (Atom X) → ℝ} (hG : Measurable (uncurry G))
    (hGS₀ : ∀ p m, p ∉ S₀ → G p m = 0) (hpred : IsPredictableFun G)
    (hint : ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ∂μ ∂P ≠ ∞) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ q ∂P
      ≤ ENNReal.ofReal (q * (2 ^ q / (2 - q) + 2 ^ (q + 1) / (q - 1)))
        * ∫⁻ ω, ∫⁻ p, ‖G p (N ω)‖ₑ ^ q ∂μ ∂P := by
  have hq0 : 0 < q := by linarith
  have hJm : Measurable fun ω => compInt G μ (N ω) := measurable_compInt_kernel N hG
  have e0 : ∀ ω, ‖compInt G μ (N ω)‖ₑ ^ q = ENNReal.ofReal (|compInt G μ (N ω)| ^ q) := fun ω => by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  simp_rw [e0]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P
    (Filter.Eventually.of_forall fun ω => abs_nonneg _)
    (continuous_abs.measurable.comp hJm).aemeasurable hq0]
  -- the function of `(t, ω, p)`
  have hg' : Measurable fun u : Ω × Atom X => |G u.2 (N u.1)| :=
    continuous_abs.measurable.comp ((measurable_comp_kernel (N := N) hG).comp
      (measurable_snd.prodMk measurable_fst))
  have hΦ : Measurable fun u : ℝ × (Ω × Atom X) => tailFun u.1 |G u.2.2 (N u.2.1)| :=
    measurable_tailFun.comp (measurable_fst.prodMk (hg'.comp measurable_snd))
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (q - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have htail : ∀ t ∈ Ioi (0 : ℝ), P {ω | t < |compInt G μ (N ω)|} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ∫⁻ ω, ∫⁻ p, tailFun t |G p (N ω)| * ENNReal.ofReal (t ^ (q - 1)) ∂μ ∂P := by
    intro t ht
    have h := measure_lt_abs_compInt_le hM hS₀ h₀ hμ₀ hG hGS₀ hpred hint ht
    have hsum : ∫⁻ ω, ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then
          ENNReal.ofReal (4 * |G p (N ω)| ^ 2 / t ^ 2) else 0) ∂μ ∂P
        + ∫⁻ ω, ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then 0 else
          ENNReal.ofReal (4 * |G p (N ω)| / t)) ∂μ ∂P
        = ∫⁻ ω, ∫⁻ p, tailFun t |G p (N ω)| ∂μ ∂P := by
      have hl : Measurable fun u : Ω × Atom X => (if |G u.2 (N u.1)| ≤ t / 2 then
          ENNReal.ofReal (4 * |G u.2 (N u.1)| ^ 2 / t ^ 2) else 0) :=
        Measurable.ite (measurableSet_le hg' measurable_const)
          (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
      have e : ∀ ω, ∫⁻ p, tailFun t |G p (N ω)| ∂μ
          = ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then
              ENNReal.ofReal (4 * |G p (N ω)| ^ 2 / t ^ 2) else 0) ∂μ
            + ∫⁻ p, (if |G p (N ω)| ≤ t / 2 then 0 else
              ENNReal.ofReal (4 * |G p (N ω)| / t)) ∂μ := by
        intro ω
        have hlω : Measurable fun p => (if |G p (N ω)| ≤ t / 2 then
            ENNReal.ofReal (4 * |G p (N ω)| ^ 2 / t ^ 2) else 0) :=
          hl.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_add_left hlω]
        refine lintegral_congr fun p => ?_
        unfold tailFun
        split_ifs <;> simp
      rw [lintegral_congr e, lintegral_add_left hl.lintegral_prod_right']
    rw [hsum] at h
    refine (mul_le_mul' h le_rfl).trans (le_of_eq ?_)
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi htail)).trans (le_of_eq ?_)
  -- Tonelli
  have hF : Measurable fun u : ℝ × (Ω × Atom X) =>
      tailFun u.1 |G u.2.2 (N u.2.1)| * ENNReal.ofReal (u.1 ^ (q - 1)) :=
    hΦ.mul (hw.comp measurable_fst)
  have hF1 : Measurable fun u : ℝ × Ω =>
      ∫⁻ p, tailFun u.1 |G p (N u.2)| * ENNReal.ofReal (u.1 ^ (q - 1)) ∂μ := by
    have h := hF.comp (by fun_prop : Measurable fun v : (ℝ × Ω) × Atom X =>
      (v.1.1, (v.1.2, v.2)))
    exact h.lintegral_prod_right'
  have hs1 : ∫⁻ t in Ioi 0, ∫⁻ ω, ∫⁻ p, tailFun t |G p (N ω)| * ENNReal.ofReal (t ^ (q - 1))
        ∂μ ∂P
      = ∫⁻ ω, (∫⁻ t in Ioi 0, ∫⁻ p, tailFun t |G p (N ω)| * ENNReal.ofReal (t ^ (q - 1)) ∂μ)
          ∂P :=
    lintegral_lintegral_swap (f := fun t ω =>
      ∫⁻ p, tailFun t |G p (N ω)| * ENNReal.ofReal (t ^ (q - 1)) ∂μ) hF1.aemeasurable
  rw [hs1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  have hF2 : Measurable fun u : ℝ × Atom X =>
      tailFun u.1 |G u.2 (N ω)| * ENNReal.ofReal (u.1 ^ (q - 1)) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  rw [lintegral_lintegral_swap (f := fun t p =>
    tailFun t |G p (N ω)| * ENNReal.ofReal (t ^ (q - 1))) hF2.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [lintegral_tailFun hq1 hq2 (abs_nonneg _), ← ENNReal.ofReal_mul hq0.le,
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
    ← ENNReal.ofReal_mul (by
      have : (0 : ℝ) < q - 1 := by linarith
      have : (0 : ℝ) < 2 - q := by linarith
      positivity)]
  congr 1
  ring

end Lp

end StablePAM

#print axioms StablePAM.integral_integral_mecke
#print axioms StablePAM.integral_compInt_eq_zero
#print axioms StablePAM.lintegral_compInt_le
#print axioms StablePAM.integral_compInt_sq
#print axioms StablePAM.lintegral_compInt_rpow_le
