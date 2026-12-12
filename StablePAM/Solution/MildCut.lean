/-
The mild equation of the cut-off solutions in compensated form, and the integrands of (1.7).

* `Gcut α β a q (p, m) = ρ_{t−s}(x−y) β z 1_{z>a} 1_{0<s<t} u_{(a,∞)}(s,y)` and
  `Gmild α β a q (p, m) = ρ_{t−s}(x−y) β z 1_{z>a} 1_{0<s<t} u(s,y)` (with `u = uStar`), for
  `q = (t,x)` and an atom `p = (s,y,z)`.  Both are jointly measurable and predictable.
* `lintegral_link_le`: `E ∫ |G| dμ ≤ m_{(a,∞)} t` when the second factor has mean `≤ 1`.
* `ae_compInt_Gcut`: almost surely `u_{(a,∞)}(t,x) = 1 + J(Gcut)`, `J(G) = ∫ G dN − ∫ G dμ`.
  This is the mild equation (2.2) of `u_{(a,∞)}` with the compensated integral.
-/
import StablePAM.Solution.Version

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

attribute [local irreducible] cutoffSolTop

variable {d : ℕ}

lemma measurable_heat_comp {B : Type*} [MeasurableSpace B] {f : B → ℝ}
    {g h : B → (Fin d → ℝ)} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun b => heat (f b) (g b) (h b) := by
  have h1 : Measurable ((fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => heat q.1 q.2.1 q.2.2)
      ∘ (fun b => (f b, g b, h b))) :=
    (measurable_heat (d := d)).comp (hf.prodMk (hg.prodMk hh))
  simp only [Function.comp_def] at h1
  exact h1

/-- `1_{0<s<t} w(z) ρ_{t−s}(x−y)` as a real number. -/
noncomputable def linkR (w : ℝ → ℝ≥0∞) (q : ℝ × (Fin d → ℝ)) (p : Atom (Fin d → ℝ)) : ℝ :=
  (link heat w 0 q p).toReal

/-- The integrand of the mild equation of `u_{(a,∞)}`. -/
noncomputable def Gcut (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Atom (Fin d → ℝ) → Measure (Atom (Fin d → ℝ)) → ℝ :=
  fun p m => linkR (weightTop β a) q p * (cutVer α β a m (p.1, p.2.1)).toReal

/-- The integrand of (1.7), with the marks `> a`. -/
noncomputable def Gmild (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Atom (Fin d → ℝ) → Measure (Atom (Fin d → ℝ)) → ℝ :=
  fun p m => linkR (weightTop β a) q p * uStar α β m (p.1, p.2.1)

lemma measurable_linkR {w : ℝ → ℝ≥0∞} (hw : Measurable w) (q : ℝ × (Fin d → ℝ)) :
    Measurable (linkR w q) :=
  ((measurable_link heat w 0 measurable_heat hw).comp
    (measurable_const.prodMk measurable_id)).ennreal_toReal

lemma linkR_nonneg (w : ℝ → ℝ≥0∞) (q : ℝ × (Fin d → ℝ)) (p : Atom (Fin d → ℝ)) :
    0 ≤ linkR w q p := ENNReal.toReal_nonneg

lemma measurable_Gcut (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Measurable (uncurry (Gcut α β a q)) := by
  have h1 : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      linkR (weightTop β a) q u.1 := (measurable_linkR (measurable_weightTop β a) q).comp
    measurable_fst
  have h2 : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      ((u.1.1, u.1.2.1), u.2) := by fun_prop
  have h3 : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      (cutVer α β a u.2 (u.1.1, u.1.2.1)).toReal :=
    ((measurable_cutVer α β a).comp h2).ennreal_toReal
  exact h1.mul h3

lemma measurable_Gmild (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Measurable (uncurry (Gmild α β a q)) := by
  have h1 : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      linkR (weightTop β a) q u.1 := (measurable_linkR (measurable_weightTop β a) q).comp
    measurable_fst
  have h2 : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      ((u.1.1, u.1.2.1), u.2) := by fun_prop
  have h3 : Measurable fun u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) =>
      uStar α β u.2 (u.1.1, u.1.2.1) := (measurable_uStar α β).comp h2
  have e : uncurry (Gmild α β a q)
      = fun u => linkR (weightTop β a) q u.1 * uStar α β u.2 (u.1.1, u.1.2.1) := by
    funext u
    rfl
  rw [e]
  exact h1.mul h3

lemma isPredictableFun_Gcut (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    IsPredictableFun (Gcut α β a q) := fun p x m h => by
  unfold Gcut
  rw [cutVer_add_dirac α β a m (q := (p.1, p.2.1)) h]

lemma isPredictableFun_Gmild (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) :
    IsPredictableFun (Gmild α β a q) := fun p x m h => by
  unfold Gmild
  rw [uStar_add_dirac α β m (q := (p.1, p.2.1)) h]

lemma link_eq_ite (w : ℝ → ℝ≥0∞) (q : ℝ × (Fin d → ℝ)) (p : Atom (Fin d → ℝ)) (V : ℝ≥0∞) :
    link heat w 0 q p * V
      = if 0 < p.1 ∧ p.1 < q.1 then w p.2.2 * (heat (q.1 - p.1) q.2 p.2.1 * V) else 0 := by
  unfold link
  split_ifs
  · ring
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

omit [IsSFiniteKernel N] in
/-- Integration against `P ⊗ dr dy ν_α(dz)` of `1_{0<s<T} w(z) G((s,y),ω)`. -/
lemma lintegral_lintegral_intensity {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {G : (ℝ × (Fin d → ℝ)) × Ω → ℝ≥0∞} (hG : Measurable G) (T : ℝ) :
    ∫⁻ ω, ∫⁻ p, (if 0 < p.1 ∧ p.1 < T then w p.2.2 * G ((p.1, p.2.1), ω) else 0)
        ∂(intensity d α) ∂P
      = (∫⁻ z, w z ∂(levyMeasure α)) * ∫⁻ s in Ioo 0 T, ∫⁻ y, ∫⁻ ω, G ((s, y), ω) ∂P := by
  have hF : Measurable fun u : Ω × Atom (Fin d → ℝ) =>
      if 0 < u.2.1 ∧ u.2.1 < T then w u.2.2.2 * G ((u.2.1, u.2.2.1), u.1) else 0 := by
    have h1 : Measurable fun u : Ω × Atom (Fin d → ℝ) => u.2.1 := by fun_prop
    refine Measurable.ite (measurableSet_Ioo.preimage h1) ?_ measurable_const
    exact (hw.comp (by fun_prop : Measurable fun u : Ω × Atom (Fin d → ℝ) => u.2.2.2)).mul
        (hG.comp (by fun_prop : Measurable fun u : Ω × Atom (Fin d → ℝ) =>
          ((u.2.1, u.2.2.1), u.1)))
  rw [lintegral_lintegral_swap (f := fun (ω : Ω) (p : Atom (Fin d → ℝ)) =>
    if 0 < p.1 ∧ p.1 < T then w p.2.2 * G ((p.1, p.2.1), ω) else 0) hF.aemeasurable]
  have e : ∀ p : Atom (Fin d → ℝ),
      ∫⁻ ω, (if 0 < p.1 ∧ p.1 < T then w p.2.2 * G ((p.1, p.2.1), ω) else 0) ∂P
        = if 0 < p.1 ∧ p.1 < T
          then w p.2.2 * (fun sy => ∫⁻ ω, G (sy, ω) ∂P) (p.1, p.2.1) else 0 := by
    intro p
    split_ifs
    · exact lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
    · simp
  simp_rw [e]
  unfold intensity
  exact lintegral_intensity (w := w) (t₀ := 0) hw hG.lintegral_prod_right' T

omit [IsSFiniteKernel N] in
/-- Exchange of `E` with `∫_0^T ds ∫ dy`. -/
lemma lintegral_swap3 {G : (ℝ × (Fin d → ℝ)) × Ω → ℝ≥0∞} (hG : Measurable G) (T : ℝ) :
    ∫⁻ ω, (∫⁻ s in Ioo 0 T, ∫⁻ y, G ((s, y), ω)) ∂P
      = ∫⁻ s in Ioo 0 T, ∫⁻ y, ∫⁻ ω, G ((s, y), ω) ∂P := by
  have h1 : Measurable (uncurry fun (ω : Ω) (s : ℝ) => ∫⁻ y, G ((s, y), ω)) := by
    have h : Measurable fun u : (Ω × ℝ) × (Fin d → ℝ) => G ((u.1.2, u.2), u.1.1) :=
      hG.comp (by fun_prop)
    exact h.lintegral_prod_right'
  rw [lintegral_lintegral_swap h1.aemeasurable]
  refine lintegral_congr fun s => ?_
  have h2 : Measurable (uncurry fun (ω : Ω) (y : Fin d → ℝ) => G ((s, y), ω)) :=
    hG.comp (by fun_prop)
  exact lintegral_lintegral_swap h2.aemeasurable

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
/-- `∫_0^t ∫ ρ_{t−s}(x−y) E V(s,y) dy ds ≤ t` when `E V(s,y) ≤ 1`. -/
lemma lintegral_heat_le {V : (ℝ × (Fin d → ℝ)) × Ω → ℝ≥0∞} (hV : Measurable V)
    (hV1 : ∀ s y, 0 ≤ s → ∫⁻ ω, V ((s, y), ω) ∂P ≤ 1) (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, heat (q.1 - s) q.2 y * V ((s, y), ω) ∂P
      ≤ ENNReal.ofReal q.1 := by
  calc ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, heat (q.1 - s) q.2 y * V ((s, y), ω) ∂P
      ≤ ∫⁻ s in Ioo 0 q.1, 1 := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        calc ∫⁻ y, ∫⁻ ω, heat (q.1 - s) q.2 y * V ((s, y), ω) ∂P
            ≤ ∫⁻ y, heat (q.1 - s) q.2 y := lintegral_mono fun y => by
              have hVs : Measurable fun ω => V ((s, y), ω) :=
                hV.comp (measurable_const.prodMk measurable_id)
              rw [lintegral_const_mul _ hVs]
              calc heat (q.1 - s) q.2 y * ∫⁻ ω, V ((s, y), ω) ∂P
                  ≤ heat (q.1 - s) q.2 y * 1 := mul_le_mul' le_rfl (hV1 s y hs.1.le)
                _ = heat (q.1 - s) q.2 y := mul_one _
          _ = 1 := heat_lintegral_eq_one (by linarith [hs.2]) q.2
    _ = ENNReal.ofReal q.1 := by
        rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]

omit [IsSFiniteKernel N] in
/-- `E ∫ 1_{0<s<t} w(z) ρ_{t−s}(x−y) V((s,y),ω) μ(dp) ≤ (∫ w dν) t` when `E V(s,y) ≤ 1`. -/
lemma lintegral_link_le {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {V : (ℝ × (Fin d → ℝ)) × Ω → ℝ≥0∞} (hV : Measurable V)
    (hV1 : ∀ s y, 0 ≤ s → ∫⁻ ω, V ((s, y), ω) ∂P ≤ 1) (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ ω, ∫⁻ p, link heat w 0 q p * V ((p.1, p.2.1), ω) ∂(intensity d α) ∂P
      ≤ (∫⁻ z, w z ∂(levyMeasure α)) * ENNReal.ofReal q.1 := by
  simp_rw [link_eq_ite]
  have hG : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => heat (q.1 - u.1.1) q.2 u.1.2 * V u :=
    ((measurable_heat (d := d)).comp (by fun_prop : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      (q.1 - u.1.1, q.2, u.1.2))).mul hV
  rw [lintegral_lintegral_intensity (α := α) hw hG q.1]
  exact mul_le_mul' le_rfl (lintegral_heat_le hV hV1 q)

lemma lintegral_cutVer_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) (s : ℝ) (y : Fin d → ℝ) (hs : 0 ≤ s) :
    ∫⁻ ω, cutVer α β a (N ω) (s, y) ∂P ≤ 1 := by
  have h : ∀ᵐ ω ∂P, cutVer α β a (N ω) (s, y) = cutoffSolTop α β a (N ω) (s, y) := by
    filter_upwards [ae_cutVer_eq (β := β) hM] with ω hω
    exact hω a (s, y)
  rw [lintegral_congr_ae h, lintegral_cutoffSolTop hM hα hβ ha hs y]

lemma lintegral_uStar_eq (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (s : ℝ) (y : Fin d → ℝ)
    (hs : 0 ≤ s) : ∫⁻ ω, ENNReal.ofReal (uStar α β (N ω) (s, y)) ∂P = 1 := by
  obtain ⟨_, h2, h3, h4⟩ := tendsto_cutoffSolTop (N := N) (P := P) (β := β) hM hα hα2 hαd hβ
    (s, y) hs
  have h : ∀ᵐ ω ∂P, ENNReal.ofReal (uStar α β (N ω) (s, y))
      = ENNReal.ofReal (solLimit N α β P (s, y) ω) := by
    filter_upwards [ae_uStar_eq (β := β) hM hα hβ (q := (s, y)) hs] with ω hω
    rw [hω]
  rw [lintegral_congr_ae h, ← ofReal_integral_eq_lintegral_ofReal h2 h3, h4, ENNReal.ofReal_one]

/-- `E ∫ |Gcut| dμ < ∞`. -/
lemma lintegral_Gcut_ne_top (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ ω, ∫⁻ p, ‖Gcut α β a q p (N ω)‖ₑ ∂(intensity d α) ∂P ≠ ∞ := by
  have hV : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => cutVer α β a (N u.2) u.1 :=
    (measurable_cutVer α β a).comp (measurable_fst.prodMk (N.measurable.comp measurable_snd))
  have hpt : ∀ ω p, ‖Gcut α β a q p (N ω)‖ₑ
      ≤ link heat (weightTop β a) 0 q p * cutVer α β a (N ω) (p.1, p.2.1) := fun ω p => by
    unfold Gcut linkR
    rw [← ENNReal.toReal_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hb := lintegral_link_le (α := α) (P := P) (measurable_weightTop β a) hV
    (fun s y hs => lintegral_cutVer_le hM hα hβ ha s y hs) q
  rw [lintegral_weightTop hα hβ ha] at hb
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ((lintegral_mono fun ω => lintegral_mono fun p => hpt ω p).trans hb)

/-- `E ∫ |Gmild| dμ < ∞`. -/
lemma lintegral_Gmild_ne_top (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a)
    (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ ω, ∫⁻ p, ‖Gmild α β a q p (N ω)‖ₑ ∂(intensity d α) ∂P ≠ ∞ := by
  have hV : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      ENNReal.ofReal (uStar α β (N u.2) u.1) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_uStar α β).comp (measurable_fst.prodMk (N.measurable.comp measurable_snd)))
  have hpt : ∀ ω p, ‖Gmild α β a q p (N ω)‖ₑ
      ≤ link heat (weightTop β a) 0 q p * ENNReal.ofReal (uStar α β (N ω) (p.1, p.2.1)) :=
    fun ω p => by
      unfold Gmild linkR
      rw [Real.eNorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg (uStar_nonneg _ _ _ _)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact mul_le_mul' ENNReal.ofReal_toReal_le le_rfl
  have hb := lintegral_link_le (α := α) (P := P) (measurable_weightTop β a) hV
    (fun s y hs => (lintegral_uStar_eq hM hα hα2 hαd hβ s y hs).le) q
  rw [lintegral_weightTop hα hβ ha] at hb
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ((lintegral_mono fun ω => lintegral_mono fun p => hpt ω p).trans hb)

/-- **Mild equation of `u_{(a,∞)}` in compensated form.**  Almost surely
`u_{(a,∞)}(t,x) = 1 + J(Gcut)`. -/
theorem ae_compInt_Gcut (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hβ : 0 ≤ β)
    {a : ℝ} (ha : 0 < a) {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, compInt (Gcut α β a q) (intensity d α) (N ω)
      = (cutoffSolTop α β a (N ω) q).toReal - 1 := by
  obtain ⟨r, x⟩ := q
  simp only at hq
  have hU : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => cutoffSolTop α β a (N u.2) u.1 :=
    measurable_cutoffSolTop
  have hG : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      heat (r - u.1.1) x u.1.2 * cutoffSolTop α β a (N u.2) u.1 :=
    (measurable_heat_comp (f := fun u : (ℝ × (Fin d → ℝ)) × Ω => r - u.1.1)
      (g := fun _ => x) (h := fun u => u.1.2) (by fun_prop) measurable_const
      (by fun_prop)).mul hU
  have hBm : Measurable fun ω => ∫⁻ s in Ioo 0 r, ∫⁻ y,
      heat (r - s) x y * cutoffSolTop α β a (N ω) (s, y) := by
    have h1 : Measurable fun u : (Ω × ℝ) × (Fin d → ℝ) => heat (r - u.1.2) x u.2 :=
      measurable_heat_comp (f := fun u : (Ω × ℝ) × (Fin d → ℝ) => r - u.1.2)
        (g := fun _ => x) (h := fun u => u.2) (by fun_prop) measurable_const (by fun_prop)
    have h2 : Measurable fun u : (Ω × ℝ) × (Fin d → ℝ) =>
        cutoffSolTop α β a (N u.1.1) (u.1.2, u.2) :=
      hU.comp (by fun_prop : Measurable fun u : (Ω × ℝ) × (Fin d → ℝ) => ((u.1.2, u.2), u.1.1))
    exact ((h1.mul h2).lintegral_prod_right').lintegral_prod_right'
  have hBfin : ∫⁻ ω, (∫⁻ s in Ioo 0 r, ∫⁻ y,
      heat (r - s) x y * cutoffSolTop α β a (N ω) (s, y)) ∂P ≠ ∞ := by
    rw [lintegral_swap3 (G := fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      heat (r - u.1.1) x u.1.2 * cutoffSolTop α β a (N u.2) u.1) hG r]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_heat_le (q := (r, x)) hU
      (fun s y hs => (lintegral_cutoffSolTop hM hα hβ ha hs y).le))
  have hAfin : ∀ᵐ ω ∂P, cutoffSolTop α β a (N ω) (r, x) < ∞ :=
    ae_lt_top (measurable_cutoffSolTop_at α β a (r, x))
      (by rw [lintegral_cutoffSolTop hM hα hβ ha hq x]; exact ENNReal.one_ne_top)
  filter_upwards [ae_cutVer_eq (β := β) hM, hAfin, ae_lt_top hBm hBfin] with ω h1 h2 h3
  have hmild := cutoffSolTop_mild hα hβ ha (N ω) hq x
  obtain ⟨A, hA⟩ : ∃ A, A = cutoffSolTop α β a (N ω) (r, x) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫⁻ s in Ioo 0 r, ∫⁻ y,
      heat (r - s) x y * cutoffSolTop α β a (N ω) (s, y) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∫⁻ p, link heat (weightTop β a) 0 (r, x) p
      * cutoffSolTop α β a (N ω) (p.1, p.2.1) ∂(N ω) := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hC] at hmild
  rw [← hA]
  have hAt : A ≠ ∞ := hA ▸ h2.ne
  have hcB : ENNReal.ofReal (massTop α β a) * B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hB ▸ h3.ne)
  have hCt : C ≠ ∞ := by
    have h : 1 + C ≠ ∞ := by rw [← hmild]; exact ENNReal.add_ne_top.mpr ⟨hAt, hcB⟩
    exact (ENNReal.add_ne_top.mp h).2
  -- the integrand
  have eG : ∀ p, Gcut α β a (r, x) p (N ω) = (link heat (weightTop β a) 0 (r, x) p
      * cutoffSolTop α β a (N ω) (p.1, p.2.1)).toReal := fun p => by
    unfold Gcut linkR
    rw [h1, ← ENNReal.toReal_mul]
  have hFm : Measurable fun p : Atom (Fin d → ℝ) => link heat (weightTop β a) 0 (r, x) p
      * cutoffSolTop α β a (N ω) (p.1, p.2.1) :=
    ((measurable_link heat (weightTop β a) 0 measurable_heat (measurable_weightTop β a)).comp
      (measurable_const.prodMk measurable_id)).mul
      (hU.comp (by fun_prop : Measurable fun p : Atom (Fin d → ℝ) => ((p.1, p.2.1), ω)))
  -- the integral against the intensity
  have hGω : Measurable fun sy : ℝ × (Fin d → ℝ) =>
      heat (r - sy.1) x sy.2 * cutoffSolTop α β a (N ω) sy := by
    have h4 : Measurable fun sy : ℝ × (Fin d → ℝ) => cutoffSolTop α β a (N ω) sy :=
      hU.comp (measurable_id.prodMk measurable_const)
    exact (measurable_heat_comp (f := fun sy : ℝ × (Fin d → ℝ) => r - sy.1) (g := fun _ => x)
      (h := fun sy => sy.2) (by fun_prop) measurable_const (by fun_prop)).mul h4
  have eμ : ∫⁻ p, link heat (weightTop β a) 0 (r, x) p
      * cutoffSolTop α β a (N ω) (p.1, p.2.1) ∂(intensity d α)
      = ENNReal.ofReal (massTop α β a) * B := by
    simp only [link_eq_ite]
    unfold intensity
    rw [hB, ← lintegral_weightTop hα hβ ha]
    exact lintegral_intensity (w := weightTop β a) (t₀ := 0) (measurable_weightTop β a) hGω r
  have hint1 : ∫ p, Gcut α β a (r, x) p (N ω) ∂(N ω) = C.toReal := by
    simp_rw [eG]
    rw [integral_toReal hFm.aemeasurable (ae_lt_top hFm (hC ▸ hCt)), hC]
  have hint2 : ∫ p, Gcut α β a (r, x) p (N ω) ∂(intensity d α)
      = (ENNReal.ofReal (massTop α β a) * B).toReal := by
    simp_rw [eG]
    rw [integral_toReal hFm.aemeasurable (ae_lt_top hFm (by rw [eμ]; exact hcB)), eμ]
  unfold compInt
  rw [hint1, hint2]
  have h := congrArg ENNReal.toReal hmild
  rw [ENNReal.toReal_add hAt hcB, ENNReal.toReal_add ENNReal.one_ne_top hCt,
    ENNReal.toReal_one] at h
  linarith

end StablePAM
