import StablePAM.Auxiliary.ColoredSums
import StablePAM.Blocks.LocalizationGrid
import StablePAM.Noise.DisjointNoise
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Spatial moment estimates and conditional projections for the thin-set bound. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM

/-- Hölder on a finite measure, written in the `q`-moment form used on each spatial cell. -/
lemma abs_integral_rpow_le_volume {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {q : ℝ} (hq : 1 < q) (hf : Integrable f μ)
    (hp : Integrable (fun x => |f x|^q) μ) :
    |∫ x, f x ∂μ|^q ≤ (μ.real univ)^(q-1) * ∫ x, |f x|^q ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hm
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  have : NeZero μ := ⟨hm⟩
  let v := μ.real univ
  have hv : 0 < v := by simp [v, measureReal_def, ENNReal.toReal_pos_iff,pos_iff_ne_zero,hm,measure_lt_top]
  have h := (convexOn_rpow hq.le).map_average_le (μ := μ) (f := fun x => |f x|) (by fun_prop (disch := positivity))
    isClosed_Ici (ae_of_all _ fun x => (by simp only [Set.mem_Ici]; exact abs_nonneg (f x))) hf.abs hp
  simp only [average_eq,smul_eq_mul] at h
  change (v⁻¹ * ∫ x, |f x| ∂μ)^q ≤ v⁻¹ * ∫ x, |f x|^q ∂μ at h
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => abs_nonneg _), Real.inv_rpow hv.le,← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hv q)] at h
  calc
    _ ≤ (∫ x, |f x| ∂μ)^q := Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs (by linarith)
    _ ≤ _ := h.trans_eq (by change _ = v^(q-1) * _; rw [show v^q = v^(q-1)*v by rw [← Real.rpow_add_one hv.ne',sub_add_cancel]]; field_simp)

/-- On each cell one may compare with any variable measurable for the local noise.
Projection onto that noise costs a factor of two in mean absolute error. -/
lemma integral_abs_sub_condExp_le_two {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {X V : Ω → ℝ}
    (hX : Integrable X P) (hV : Integrable V P) (hmV : StronglyMeasurable[m] V) :
    (∫ ω, |X ω-P[X|m] ω| ∂P) ≤ 2 * ∫ ω, |X ω-V ω| ∂P := by
  have hsub := condExp_sub (m := m) hX hV
  rw [condExp_of_stronglyMeasurable (μ := P) hm hmV hV] at hsub
  have hc := integral_abs_condExp_le (μ := P) (m := m) (X-V)
  have he : (∫ ω, |P[X-V|m] ω| ∂P) = ∫ ω, |P[X|m] ω-V ω| ∂P := integral_congr_ae (hsub.fun_comp abs)
  rw [he] at hc
  calc
    _ ≤ ∫ ω, |X ω-V ω|+|P[X|m] ω-V ω| ∂P := by
      apply integral_mono (hX.sub integrable_condExp).abs ((hX.sub hV).abs.add (integrable_condExp.sub hV).abs)
      intro ω
      exact (abs_sub_le (X ω) (V ω) (P[X|m] ω)).trans_eq (by rw [abs_sub_comm (V ω)]; rfl)
    _ ≤ _ := by
      have h₁ : Integrable (fun ω => |X ω-V ω|) P := (hX.sub hV).abs
      have h₂ : Integrable (fun ω => |P[X|m] ω-V ω|) P := (integrable_condExp.sub hV).abs
      rw [integral_add h₁ h₂]; change _ ≤ ∫ ω, |X ω-V ω| ∂P at hc; linarith

/-- Conditional projections on disjoint color classes of noise are independent. -/
theorem iIndepFun_condExp_restrict_noise {Ω X J : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)}
    {μ : Measure (Atom X)} [SigmaFinite μ] [IsSFiniteKernel N] (hN : SatisfiesMecke N P μ)
    (A : J → Set (Atom X)) (hm : ∀ j, MeasurableSet (A j))
    (hd : ∀ i j, i ≠ j → μ (A i ∩ A j) = 0) (Y : J → Ω → ℝ) :
    iIndepFun (fun j => P[Y j | MeasurableSpace.comap (fun ω => (N ω).restrict (A j)) inferInstance]) P := by
  let V (j : J) (ω : Ω) := (N ω).restrict (A j)
  let m (j : J) := MeasurableSpace.comap (V j) inferInstance
  have hme (j : J) : StronglyMeasurable[m j] (P[Y j|m j]) := stronglyMeasurable_condExp
  choose g hg he using fun j => (hme j).exists_eq_measurable_comp
  have h := (iIndepFun_restrict_noise hN A hm hd).comp g (fun j => (hg j).measurable)
  change iIndepFun (fun j => P[Y j|m j]) P
  simpa only [he] using h

/-- Spatial averaging of any jointly measurable field with a uniform pointwise
`q`-moment. This allows zero-volume cells and random fields with arbitrary sign. -/
theorem spatial_integral_q_moment {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : X → Ω → ℝ} (hm : Measurable (uncurry f)) {q M : ℝ} (hq : 1 < q)
    (hL : ∀ x, Integrable (fun ω => |f x ω|^q) P) (hM : ∀ x, (∫ ω, |f x ω|^q ∂P) ≤ M) :
    MemLp (fun ω => ∫ x, f x ω ∂μ) (ENNReal.ofReal q) P ∧
      (∫ ω, |∫ x, f x ω ∂μ|^q ∂P) ≤ (μ.real univ)^(q-1) * (μ.real univ * M) := by
  have hq0 : 0 < q := by linarith
  let g := fun v : X × Ω => |f v.1 v.2|^q
  have hgm : Measurable g := (continuous_abs.measurable.comp hm).pow_const q
  have hpos (x : X) (ω : Ω) : 0 ≤ g (x,ω) := Real.rpow_nonneg (abs_nonneg _) _
  have hg : Integrable g (μ.prod P) := by
    apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hL, (integrable_const M).mono' hgm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    apply ae_of_all; intro x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos x _),abs_of_nonneg (integral_nonneg (hpos x))] using hM x
  have hf : Integrable (uncurry f) (μ.prod P) := by
    have h := integrable_norm_rpow_of_le (f := uncurry f) hm.aestronglyMeasurable (by norm_num : (0:ℝ)≤1) hq0.le hq.le (by simpa only [g,uncurry,Real.norm_eq_abs] using hg)
    apply (integrable_norm_iff hm.aestronglyMeasurable).mp
    simpa using h
  have hme : Measurable (fun ω => ∫ x, f x ω ∂μ) := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hb : ∀ᵐ ω ∂P, |∫ x, f x ω ∂μ|^q ≤ (μ.real univ)^(q-1) * ∫ x, g (x,ω) ∂μ := by
    filter_upwards [hf.prod_left_ae,hg.prod_left_ae] with ω hfω hgω using abs_integral_rpow_le_volume hq hfω hgω
  have hmaj : Integrable (fun ω => (μ.real univ)^(q-1) * ∫ x, g (x,ω) ∂μ) P := hg.integral_prod_right.const_mul _
  have hI : Integrable (fun ω => |∫ x, f x ω ∂μ|^q) P := hmaj.mono' ((continuous_abs.measurable.comp hme).pow_const q).aestronglyMeasurable (by simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hb)
  refine ⟨(integrable_norm_rpow_iff hme.aestronglyMeasurable (by simp [hq0]) ENNReal.ofReal_ne_top).mp (by simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hI), ?_⟩
  apply (integral_mono_ae hI hmaj hb).trans
  rw [integral_const_mul, ← integral_integral_swap hg]
  gcongr
  calc
    _ ≤ ∫ _x, M ∂μ := integral_mono hg.integral_prod_left (integrable_const _) hM
    _ = _ := by simp [smul_eq_mul]

end StablePAM
