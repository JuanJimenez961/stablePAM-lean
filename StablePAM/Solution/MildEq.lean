/-
The mild equation (1.7) for the limit `u`, with the large marks handled by the `L¹` bound and
the small marks by the `Lᵖ` inequality under the conditional moments.

Part 1 (this section): convergence in measure, the difference `D_a = |u − u_{(a,∞)}|`, the
splitting of the integrand of (1.7) at the mark `1`, and the large marks.
-/
import StablePAM.Solution.MildCut

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

attribute [local irreducible] cutoffSolTop

section InMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {l : Filter ι}

lemma tendstoInMeasure_add {f g : ι → Ω → ℝ} {F G : Ω → ℝ} (hf : TendstoInMeasure P f l F)
    (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun ω => F ω + G ω) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hsub : ∀ i, {ω | ε ≤ edist (f i ω + g i ω) (F ω + G ω)}
      ⊆ {ω | ε / 2 ≤ edist (f i ω) (F ω)} ∪ {ω | ε / 2 ≤ edist (g i ω) (G ω)} := by
    intro i ω hω
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h
    have h1 : edist (f i ω + g i ω) (F ω + G ω) ≤ edist (f i ω) (F ω) + edist (g i ω) (G ω) :=
      edist_add_add_le _ _ _ _
    have h2 : edist (f i ω) (F ω) + edist (g i ω) (G ω) < ε / 2 + ε / 2 :=
      ENNReal.add_lt_add h.1 h.2
    rw [ENNReal.add_halves] at h2
    exact absurd hω (not_le.mpr (h1.trans_lt h2))
  have h0 : Tendsto (fun i => P {ω | ε / 2 ≤ edist (f i ω) (F ω)}
      + P {ω | ε / 2 ≤ edist (g i ω) (G ω)}) l (𝓝 0) := by
    simpa using (hf _ hε2).add (hg _ hε2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun i => zero_le)
    fun i => (measure_mono (hsub i)).trans (measure_union_le _ _)

lemma tendstoInMeasure_congr {f f' : ι → Ω → ℝ} {F F' : Ω → ℝ} (hf : TendstoInMeasure P f l F)
    (h : ∀ᶠ i in l, f i =ᵐ[P] f' i) (hF : F =ᵐ[P] F') : TendstoInMeasure P f' l F' := by
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with i hi
  refine measure_congr ?_
  filter_upwards [hi, hF] with ω h1 h2
  rw [h1, h2]

/-- Convergence in measure from `E|f_i - F| → 0`. -/
lemma tendstoInMeasure_of_lintegral {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (fun ω => f i ω - F ω) P) (h : Tendsto (fun i => ∫⁻ ω, ‖f i ω - F ω‖ₑ ∂P) l (𝓝 0)) : TendstoInMeasure P f l F := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  refine h.congr' (Eventually.of_forall fun i => ?_)
  show _ = eLpNorm (fun ω => f i ω - F ω) 1 P
  rw [eLpNorm_one_eq_lintegral_eNorm (hf i)]

end InMeasure

lemma weightTop_ne_top (β a z : ℝ) : weightTop β a z ≠ ∞ := by
  unfold weightTop
  by_cases h : z ∈ Ioi a
  · rw [indicator_of_mem h]; exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top

variable {d : ℕ}

lemma link_ne_top {w : ℝ → ℝ≥0∞} (hw : ∀ z, w z ≠ ∞) (q : ℝ × (Fin d → ℝ))
    (p : Atom (Fin d → ℝ)) : link heat w 0 q p ≠ ∞ := by
  unfold link
  split_ifs
  · exact ENNReal.mul_ne_top (hw _) ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-! ### The difference `D_a = |u − u_{(a,∞)}|` -/

/-- `D_a(m)(s,y) = |u(s,y) − u_{(a,∞)}(s,y)|`, both at the finitized configuration. -/
noncomputable def Dfun (α β a : ℝ) (m : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) :
    ℝ≥0∞ :=
  ‖uStar α β m q - (cutVer α β a m q).toReal‖ₑ

lemma measurable_Dfun (α β a : ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Measure (Atom (Fin d → ℝ)) => Dfun α β a u.2 u.1 :=
  ((measurable_uStar α β).sub (measurable_cutVer α β a).ennreal_toReal).eNorm

attribute [irreducible] Dfun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

omit [IsSFiniteKernel N] in
lemma measurable_Dfun_kernel (α β a : ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω => Dfun α β a (N u.2) u.1 :=
  (measurable_Dfun α β a).comp (measurable_fst.prodMk (N.measurable.comp measurable_snd))

lemma Dfun_le (a : ℝ) (m : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) :
    Dfun α β a m q ≤ ENNReal.ofReal (uStar α β m q) + cutVer α β a m q := by
  unfold Dfun
  refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
  · rw [Real.eNorm_eq_ofReal (uStar_nonneg _ _ _ _)]
  · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le

lemma lintegral_Dfun_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) (s : ℝ)
    (y : Fin d → ℝ) (hs : 0 ≤ s) : ∫⁻ ω, Dfun α β a (N ω) (s, y) ∂P ≤ 2 := by
  have h1 : Measurable fun ω => ENNReal.ofReal (uStar α β (N ω) (s, y)) :=
    ENNReal.measurable_ofReal.comp ((measurable_uStar α β).comp
      (measurable_const.prodMk N.measurable))
  calc ∫⁻ ω, Dfun α β a (N ω) (s, y) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (uStar α β (N ω) (s, y)) + cutVer α β a (N ω) (s, y) ∂P :=
        lintegral_mono fun ω => Dfun_le a _ _
    _ = ∫⁻ ω, ENNReal.ofReal (uStar α β (N ω) (s, y)) ∂P
          + ∫⁻ ω, cutVer α β a (N ω) (s, y) ∂P := lintegral_add_left h1 _
    _ ≤ 1 + 1 := add_le_add (lintegral_uStar_eq hM hα hα2 hαd hβ s y hs).le
          (lintegral_cutVer_le hM hα hβ ha s y hs)
    _ = 2 := one_add_one_eq_two

/-- `E D_a(s,y) → 0` as `a ↓ 0`. -/
lemma tendsto_lintegral_Dfun (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (s : ℝ) (y : Fin d → ℝ)
    (hs : 0 ≤ s) :
    Tendsto (fun a => ∫⁻ ω, Dfun α β a (N ω) (s, y) ∂P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h, h2, -, -⟩ := tendsto_cutoffSolTop (N := N) (P := P) (β := β) hM hα hα2 hαd hβ
    (s, y) hs
  refine h.congr' (Eventually.of_forall fun a => ?_)
  have hm : AEStronglyMeasurable (fun ω => (cutoffSolTop α β a (N ω) (s, y)).toReal
      - solLimit N α β P (s, y) ω) P :=
    ((measurable_cutoffSolTop_at α β a (s, y)).ennreal_toReal.aestronglyMeasurable).sub
      h2.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_cutVer_eq (β := β) hM, ae_uStar_eq (β := β) hM hα hβ (q := (s, y)) hs]
    with ω h1 h2
  unfold Dfun
  rw [h1, h2, eNorm_sub_rev]

/-! ### Dominated convergence in `(s,y)` -/

lemma setLIntegral_eq_prod {F : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) (T : ℝ) :
    ∫⁻ s in Ioo 0 T, ∫⁻ y, F (s, y)
      = ∫⁻ z, F z ∂(((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))).restrict
          (Ioo 0 T ×ˢ univ)) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hF.aemeasurable]

/-- Dominated convergence for `∫_0^T ∫ F_a(s,y) dy ds → 0`. -/
lemma tendsto_setLIntegral_zero {F : ℝ → ℝ × (Fin d → ℝ) → ℝ≥0∞} (hFm : ∀ a, Measurable (F a))
    {B : ℝ × (Fin d → ℝ) → ℝ≥0∞} {T : ℝ}
    (hB : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s y, s ∈ Ioo 0 T → F a (s, y) ≤ B (s, y))
    (hBm : Measurable B) (hBfin : ∫⁻ s in Ioo 0 T, ∫⁻ y, B (s, y) ≠ ∞)
    (hlim : ∀ᵐ z ∂(((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))).restrict
      (Ioo 0 T ×ˢ univ)), Tendsto (fun a => F a z) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => ∫⁻ s in Ioo 0 T, ∫⁻ y, F a (s, y)) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [setLIntegral_eq_prod (hFm _) T]
  rw [setLIntegral_eq_prod hBm T] at hBfin
  have h := tendsto_lintegral_filter_of_dominated_convergence' (f := fun _ => 0) B
    (Eventually.of_forall fun a => (hFm a).aemeasurable) ?_ hBfin hlim
  · simpa using h
  · filter_upwards [hB] with a ha
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    exact ha z.1 z.2 hz.1

/-! ### Splitting the integrand at the mark `1` -/

/-- `Gmild − Gcut`, restricted to marks in the set `I`. -/
noncomputable def Hpart (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (I : Set ℝ) :
    Atom (Fin d → ℝ) → Measure (Atom (Fin d → ℝ)) → ℝ :=
  fun p m => (markSet I).indicator (fun p => Gmild α β a q p m - Gcut α β a q p m) p

lemma measurable_Hpart (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (uncurry (Hpart α β a q I)) := by
  have hS : MeasurableSet {u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) |
      u.1 ∈ markSet I} := (measurableSet_markSet hI).preimage measurable_fst
  have e : uncurry (Hpart α β a q I) = {u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) |
      u.1 ∈ markSet I}.indicator fun u => Gmild α β a q u.1 u.2 - Gcut α β a q u.1 u.2 := by
    funext u
    by_cases hu : u.1 ∈ markSet I
    · simp only [uncurry, Hpart, indicator_of_mem hu]
      rw [indicator_of_mem (show u ∈ {u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) |
        u.1 ∈ markSet I} from hu)]
    · simp only [uncurry, Hpart, indicator_of_notMem hu]
      rw [indicator_of_notMem (show u ∉ {u : Atom (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) |
        u.1 ∈ markSet I} from hu)]
  rw [e]
  exact ((measurable_Gmild α β a q).sub (measurable_Gcut α β a q)).indicator hS

lemma isPredictableFun_Hpart (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (I : Set ℝ) :
    IsPredictableFun (Hpart α β a q I) := fun p x m h => by
  unfold Hpart
  by_cases hp : p ∈ markSet I
  · simp only [indicator_of_mem hp]
    rw [isPredictableFun_Gmild α β a q p x m h, isPredictableFun_Gcut α β a q p x m h]
  · simp only [indicator_of_notMem hp]

/-- `|Hpart| ≤ 1_{0<s<t} w_I(z) ρ_{t−s}(x−y) D_a(s,y)`, `w_I = 1_I weightTop β a`. -/
lemma enorm_Hpart_le (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (I : Set ℝ) (p : Atom (Fin d → ℝ))
    (m : Measure (Atom (Fin d → ℝ))) :
    ‖Hpart α β a q I p m‖ₑ
      ≤ link heat (I.indicator (weightTop β a)) 0 q p * Dfun α β a m (p.1, p.2.1) := by
  unfold Hpart
  by_cases hp : p ∈ markSet I
  · rw [indicator_of_mem hp]
    have e : link heat (I.indicator (weightTop β a)) 0 q p = link heat (weightTop β a) 0 q p := by
      unfold link
      rw [indicator_of_mem (show p.2.2 ∈ I from hp)]
    rw [e]
    unfold Gmild Gcut Dfun linkR
    rw [← mul_sub, eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (link_ne_top (weightTop_ne_top β a) q p)]
  · rw [indicator_of_notMem hp, eNorm_zero]
    exact zero_le

lemma Gmild_eq_add (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (p : Atom (Fin d → ℝ))
    (m : Measure (Atom (Fin d → ℝ))) :
    Gmild α β a q p m
      = (Gcut α β a q p m + Hpart α β a q (Ioi 1) p m) + Hpart α β a q (Iic 1) p m := by
  unfold Hpart
  by_cases h : 1 < p.2.2
  · rw [indicator_of_mem (show p ∈ markSet (Ioi (1 : ℝ)) from h),
      indicator_of_notMem (show p ∉ markSet (Iic (1 : ℝ)) from fun h' => not_le.mpr h h')]
    ring
  · rw [indicator_of_notMem (show p ∉ markSet (Ioi (1 : ℝ)) from h),
      indicator_of_mem (show p ∈ markSet (Iic (1 : ℝ)) from not_lt.mp h)]
    ring

/-- Almost surely `J(Gmild) = (u_{(a,∞)}(t,x) − 1) + J(H_{>1}) + J(H_{≤1})`. -/
theorem ae_compInt_Gmild_eq (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a)
    {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, compInt (Gmild α β a q) (intensity d α) (N ω)
      = ((cutoffSolTop α β a (N ω) q).toReal - 1)
        + compInt (Hpart α β a q (Ioi 1)) (intensity d α) (N ω)
        + compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω) := by
  have hM' : MeckeOn univ N P (intensity d α) := meckeOn_of_satisfiesMecke hM univ
  have hIm := ae_integrable_of_mecke hM' (measurable_Gmild α β a q) (fun p m hp => absurd trivial hp)
    (isPredictableFun_Gmild α β a q) (lintegral_Gmild_ne_top hM hα hα2 hαd hβ ha q)
  have hIc := ae_integrable_of_mecke hM' (measurable_Gcut α β a q) (fun p m hp => absurd trivial hp)
    (isPredictableFun_Gcut α β a q) (lintegral_Gcut_ne_top hM hα hβ ha q)
  filter_upwards [hIm, hIc, ae_compInt_Gcut hM hα hβ ha hq] with ω h1 h2 h3
  have hI1 : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have hI2 : MeasurableSet (markSet (X := Fin d → ℝ) (Iic (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Iic
  have k1 : Integrable (fun p => Hpart α β a q (Ioi 1) p (N ω)) (N ω) :=
    (h1.1.sub h2.1).indicator hI1
  have k2 : Integrable (fun p => Hpart α β a q (Iic 1) p (N ω)) (N ω) :=
    (h1.1.sub h2.1).indicator hI2
  have k1' : Integrable (fun p => Hpart α β a q (Ioi 1) p (N ω)) (intensity d α) :=
    (h1.2.sub h2.2).indicator hI1
  have k2' : Integrable (fun p => Hpart α β a q (Iic 1) p (N ω)) (intensity d α) :=
    (h1.2.sub h2.2).indicator hI2
  have e : Gmild α β a q = fun p m => (Gcut α β a q p m + Hpart α β a q (Ioi 1) p m)
      + Hpart α β a q (Iic 1) p m := by
    funext p m
    exact Gmild_eq_add α β a q p m
  rw [e, compInt_add (h2.1.add k1) k2 (h2.2.add k1') k2', compInt_add h2.1 k1 h2.2 k1', h3]

/-! ### The large marks -/

/-- `E|J(H_{>1})| → 0` as `a ↓ 0`. -/
theorem tendsto_compInt_Hbig (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) (q : ℝ × (Fin d → ℝ)) :
    Tendsto (fun a => ∫⁻ ω, ‖compInt (Hpart α β a q (Ioi 1)) (intensity d α) (N ω)‖ₑ ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hM' : MeckeOn univ N P (intensity d α) := meckeOn_of_satisfiesMecke hM univ
  have hF : ∀ a, Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      heat (q.1 - u.1.1) q.2 u.1.2 * Dfun α β a (N u.2) u.1 := fun a =>
    (measurable_heat_comp (f := fun u : (ℝ × (Fin d → ℝ)) × Ω => q.1 - u.1.1)
      (g := fun _ => q.2) (h := fun u => u.1.2) (by fun_prop) measurable_const
      (by fun_prop)).mul (measurable_Dfun_kernel α β a)
  -- the bound by the intensity integral
  have hw : ∀ a, 0 < a → a ≤ 1 →
      (Ioi (1 : ℝ)).indicator (weightTop β a) = weightTop β 1 := fun a ha ha1 => by
    funext z
    unfold weightTop
    by_cases hz : z ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ioi a from lt_of_le_of_lt ha1 hz),
        indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have key : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∫⁻ ω, ‖compInt (Hpart α β a q (Ioi 1)) (intensity d α) (N ω)‖ₑ ∂P
        ≤ 2 * (ENNReal.ofReal (massTop α β 1) * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω,
          heat (q.1 - s) q.2 y * Dfun α β a (N ω) (s, y) ∂P) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    refine (lintegral_compInt_le hM' (measurable_Hpart α β a q measurableSet_Ioi)
      (fun p m hp => absurd trivial hp) (isPredictableFun_Hpart α β a q _)).trans
      (mul_le_mul' le_rfl ?_)
    calc ∫⁻ ω, ∫⁻ p, ‖Hpart α β a q (Ioi 1) p (N ω)‖ₑ ∂(intensity d α) ∂P
        ≤ ∫⁻ ω, ∫⁻ p, link heat ((Ioi (1 : ℝ)).indicator (weightTop β a)) 0 q p
            * Dfun α β a (N ω) (p.1, p.2.1) ∂(intensity d α) ∂P :=
          lintegral_mono fun ω => lintegral_mono fun p => enorm_Hpart_le α β a q _ p _
      _ = ENNReal.ofReal (massTop α β 1) * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω,
          heat (q.1 - s) q.2 y * Dfun α β a (N ω) (s, y) ∂P := by
        rw [hw a ha.1 ha.2.le]
        simp_rw [link_eq_ite]
        rw [lintegral_lintegral_intensity (α := α) (measurable_weightTop β 1) (hF a) q.1,
          lintegral_weightTop hα hβ one_pos]
  -- dominated convergence
  have hlim : Tendsto (fun a => ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω,
      heat (q.1 - s) q.2 y * Dfun α β a (N ω) (s, y) ∂P) (𝓝[>] 0) (𝓝 0) := by
    have hFm : ∀ a, Measurable fun z : ℝ × (Fin d → ℝ) => ∫⁻ ω,
        heat (q.1 - z.1) q.2 z.2 * Dfun α β a (N ω) z ∂P := fun a => (hF a).lintegral_prod_right'
    have hB : Measurable fun z : ℝ × (Fin d → ℝ) => 2 * heat (q.1 - z.1) q.2 z.2 :=
      measurable_const.mul (measurable_heat_comp (f := fun z : ℝ × (Fin d → ℝ) => q.1 - z.1)
        (g := fun _ => q.2) (h := fun z => z.2) (by fun_prop) measurable_const (by fun_prop))
    refine tendsto_setLIntegral_zero (F := fun a z => ∫⁻ ω,
      heat (q.1 - z.1) q.2 z.2 * Dfun α β a (N ω) z ∂P) hFm ?_ hB ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha s y hs
      have hDm : Measurable fun ω => Dfun α β a (N ω) (s, y) :=
        (measurable_Dfun_kernel α β a).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hDm, mul_comm]
      exact mul_le_mul' (lintegral_Dfun_le hM hα hα2 hαd hβ ha s y hs.1.le) le_rfl
    · refine ne_top_of_le_ne_top (b := ∫⁻ s in Ioo 0 q.1, 2) ?_ ?_
      · rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
      · refine setLIntegral_mono' measurableSet_Ioo fun s hs => le_of_eq ?_
        rw [lintegral_const_mul _ (measurable_heat_comp (f := fun _ : Fin d → ℝ => q.1 - s)
          (g := fun _ => q.2) (h := fun y => y) measurable_const measurable_const
          measurable_id), heat_lintegral_eq_one (by linarith [hs.2]) q.2, mul_one]
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      have e : ∀ a, ∫⁻ ω, heat (q.1 - z.1) q.2 z.2 * Dfun α β a (N ω) z ∂P
          = heat (q.1 - z.1) q.2 z.2 * ∫⁻ ω, Dfun α β a (N ω) (z.1, z.2) ∂P := fun a =>
        lintegral_const_mul _ ((measurable_Dfun_kernel α β a).comp
          (measurable_const.prodMk measurable_id))
      simp_rw [e]
      have h := ENNReal.Tendsto.const_mul (tendsto_lintegral_Dfun (N := N) (P := P) hM hα hα2 hαd
        hβ z.1 z.2 hz.1.1.le) (Or.inr (ENNReal.ofReal_ne_top (r := ∏ i, heat1 (q.1 - z.1)
          (q.2 i - z.2 i))) : (0 : ℝ≥0∞) ≠ 0 ∨ heat (q.1 - z.1) q.2 z.2 ≠ ∞)
      simpa using h
  have h2 := (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hlim
    (Or.inr (ENNReal.ofReal_ne_top (r := massTop α β 1)))) (Or.inr ENNReal.ofNat_ne_top :
      (_ : ℝ≥0∞) ≠ 0 ∨ (2 : ℝ≥0∞) ≠ ∞))
  simp only [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun a => zero_le) key

end StablePAM
