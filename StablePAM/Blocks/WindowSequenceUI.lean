import StablePAM.Blocks.WindowUniformTail

/-! The uniform-integrability conclusion of Lemma 5.14 on the original probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM.SectionFour

private theorem tail_norm_le_twice_excess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X P)
    {K : ℝ} (hK : 0 ≤ K) {B : ℝ≥0} (hB : 2*K ≤ (B:ℝ)) :
    eLpNorm ({ω | B ≤ ‖X ω‖₊}.indicator X) 1 P ≤ ENNReal.ofReal (2*∫ ω, absoluteExcess K (X ω) ∂P) := by
  have hs : MeasurableSet {ω | B ≤ ‖X ω‖₊} := measurableSet_le measurable_const hm.nnNorm
  let Y := fun ω => absoluteExcess K (X ω)
  have hY : Integrable Y P := by
    apply hi.norm.mono' (((absoluteExcess_lipschitz K).continuous.measurable.comp hm).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    exact max_le (sub_le_self _ hK) (abs_nonneg _)
  rw [eLpNorm_one_eq_lintegral_eNorm ((hm.indicator hs).aestronglyMeasurable),
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hY.const_mul 2)
      (ae_of_all _ fun ω => mul_nonneg (by norm_num) (le_max_right _ _))]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases hω : B ≤ ‖X ω‖₊
  · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hω, Real.eNorm_eq_ofReal_abs]
    have hh : (B:ℝ) ≤ |X ω| := hω
    exact ENNReal.ofReal_le_ofReal (by dsimp [Y,absoluteExcess]; linarith [le_max_left (|X ω|-K) 0])
  · simp [Set.indicator,hω]

/-- For any Rₙ → ∞ with an eventually bounded critical parameter, the full
averages are uniformly integrable in the probability sense, including every
term in the finite initial segment. -/
theorem uniformIntegrable_fullWindowAverage_sequence
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t Λ : ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α) (hα2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hΛ : 0≤Λ)
    {R β : ℕ → ℝ} (hr : Tendsto R atTop atTop) (hβ : ∀ n, 0<β n)
    (hbudget : ∀ᶠ n in atTop, comparisonRate α (β n) (R n)≤Λ) :
    UniformIntegrable (fun n ω => fullWindowAverage α (β n) (R n) t (N ω)) 1 P := by
  have hβ1 := eventually_coupling_le_one_of_tendsto hα hr hbudget
  let X := fun n ω => fullWindowAverage α (β n) (R n) t (N ω)
  have hm n : Measurable (X n) := measurable_fullWindowAverage
  have hi n : Integrable (X n) P := integrable_fullWindowAverage hN hα hα2 hd (hβ n).le ht.le
  let q := (1+α)/2
  have hq : 1<q := by dsimp [q]; linarith
  have hqa : q<α := by dsimp [q]; linarith
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec hα2 hd
  obtain ⟨C,hC,H⟩ := fullWindowLaw_absoluteExcess_bounded hα hp hp2 hpd hq hqa ht hΛ
  let A := (2:ℝ)^(d+1)*α*t/(α-1)
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hm n).aestronglyMeasurable)
  intro ε hε
  obtain ⟨η,hη,hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hη' : 0<(η:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hη)
  have hlim : Tendsto (fun K : ℝ => K^(1-q)*C^q) atTop (𝓝 0) := by
    simpa only [show 1-q= -(q-1) by ring, zero_mul] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).mul_const (C^q)
  obtain ⟨K,hK,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually_lt_const (show 0<(η:ℝ)/4 by positivity))).exists
  have hrest : Tendsto (fun n => A*(R n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hr).const_mul A
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (((hr.eventually_ge_atTop 1).and hβ1).and
    (hbudget.and (hrest.eventually_lt_const (show 0<(η:ℝ)/4 by positivity))))
  have hpref := uniformIntegrable_finite (μ := P) (f := fun n : Fin n₀ => X n.val)
    (p := (1:ℝ≥0∞)) le_rfl ENNReal.one_ne_top (fun n => memLp_one_iff_integrable.mpr (hi n.val))
  obtain ⟨B,hB⟩ := hpref.spec one_ne_zero ENNReal.one_ne_top hε
  let D := max B (2*K).toNNReal
  refine ⟨D,?_⟩
  intro n
  change eLpNorm ({ω | D ≤ ‖X n ω‖₊}.indicator (X n)) 1 P ≤ ε
  by_cases hn : n<n₀
  · apply le_trans _ (hB ⟨n,hn⟩)
    apply eLpNorm_mono ((hm n).indicator (measurableSet_le measurable_const (hm n).nnNorm)).aestronglyMeasurable
    intro ω
    by_cases he : D ≤ ‖X n ω‖₊
    · simp [Set.indicator, he, (show B ≤ ‖X n ω‖₊ from (le_max_left ..).trans he)]
    · simp [Set.indicator,he]
  · obtain ⟨⟨hR,hβn⟩,hbn,herr⟩ := hn₀ n (le_of_not_gt hn)
    have he := H (hβ n) hβn hR hK hbn hN
    rw [integral_fullWindowLaw (absoluteExcess_lipschitz K).continuous.measurable] at he
    have hle : 2*K ≤ (D:ℝ) := (Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right B (2*K).toNNReal)
    apply (tail_norm_le_twice_excess (hm n) (hi n) hK.le hle).trans
    apply le_trans _ hηε.le
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [X]
    dsimp only [A] at herr
    linarith only [he,hsmall,herr]

end StablePAM.SectionFour
