import StablePAM.Windows.SameNoiseBoundary
import StablePAM.Noise.SharpNoiseCutoff
import StablePAM.Windows.NonlinearWindowRemainder

/-! Removing both cutoffs in the same-noise comparison (Lemma 3.4). -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t a b R p : ℝ}

private noncomputable def absDist (P : Measure Ω) (X Y : Ω → ℝ) := ∫ ω, |X ω-Y ω| ∂P

private lemma absDist_triangle {X Y Z : Ω → ℝ} (hx : Integrable X P) (hy : Integrable Y P) (hz : Integrable Z P) :
    absDist P X Z ≤ absDist P X Y + absDist P Y Z := by
  unfold absDist
  have hxy : Integrable (fun ω => |X ω-Y ω|) P := (hx.sub hy).abs
  have hyz : Integrable (fun ω => |Y ω-Z ω|) P := (hy.sub hz).abs
  rw [← integral_add hxy hyz]
  apply integral_mono (hx.sub hz).abs ((hx.sub hy).abs.add (hy.sub hz).abs)
  intro ω
  exact abs_sub_le (X ω) (Y ω) (Z ω)

private lemma absDist_cutoff_limit {g : SpaceTime d → ℝ} (hg : Measurable g) {Z : Ω → ℝ}
    (hZ : IsDetStableIntegral N P α g Z) :
    Tendsto (fun a => absDist P (fun ω => detMarkIntegral α g (Ioi a) (N ω)) Z) (𝓝[>] 0) (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hZ.cutoff_l1
  simp only [Function.comp_def,ENNReal.toReal_zero] at h
  apply h.congr'
  exact .of_forall fun a => by
    have hm : Measurable (fun ω => detMarkIntegral α g (Ioi a) (N ω)-Z ω) := (measurable_detMarkIntegral (α := α) (N := N) hg (measurableSet_Ioi (a := a))).sub hZ.measurable
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,absDist,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) (continuous_abs.measurable.comp hm).aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]

/-- The four terms of (3.4), before choosing b as a power of R. -/
theorem same_noise_cutoff_removal (hN : SatisfiesMecke N P (intensity d α)) (hd : 1 ≤ d)
    (ha : 1 < α) (hp : α < p) (hp2 : p < 2) (hpd : (d:ℝ)*(p-1)/2 < 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hb : 1 ≤ b) (hlog : α*β^α*Real.log b ≤ 1) (hR : 0 < R) (ht : 0 < t)
    {Z : Ω → ℝ} (hZ : IsDetStableIntegral N P α (sharpStableAmplitude d α R t) Z) :
    (∫ ω, |fullWindowAverage α β R t (N ω)-Z ω| ∂P) ≤
      nonlinearRemainderConstant d α p t * (β+(α*β^α*Real.log b)^(1/α)) +
      ((Real.sqrt (α/(2-α))+2*α/(α-1))*(((2:ℝ)^d*d*Real.sqrt (2/Real.pi))*t*Real.sqrt t)^(1/α))*R^(-1/α) +
      (((2:ℝ)^(d+1)*α*t/(α-1))+(2*(α/(α-1))*(2:ℝ)^d*t))*(R^((d:ℝ)/α)/b)^(α-1) := by
  let U := fun ω => fullWindowAverage α β R t (N ω)
  let H := heatStableAmplitude d α R t
  let B := sharpStableAmplitude d α R t
  let N₁ := nonlinearRemainderConstant d α p t * (β+(α*β^α*Real.log b)^(1/α))
  let B₁ := ((Real.sqrt (α/(2-α))+2*α/(α-1))*(((2:ℝ)^d*d*Real.sqrt (2/Real.pi))*t*Real.sqrt t)^(1/α))*R^(-1/α)
  let T₁ := ((2:ℝ)^(d+1)*α*t/(α-1))*(R^((d:ℝ)/α)/b)^(α-1)
  let T₂ := (2*(α/(α-1))*(2:ℝ)^d*t)*(R^((d:ℝ)/α)/b)^(α-1)
  have hpdα : (d:ℝ)*(α-1)/2 < 1 := by
    apply lt_of_le_of_lt _ hpd
    gcongr
  have hiU : Integrable U P := integrable_fullWindowAverage hN ha (hp.trans hp2) hpdα hβ.le ht.le
  have hiH : Integrable H := by simpa only [Real.rpow_one] using integrable_heatStableAmplitude_rpow (d := d) (α := α) (t := t) hR (le_refl (1:ℝ))
  have hiB : Integrable B := by simpa only [Real.rpow_one] using integrable_sharpStableAmplitude_rpow (d := d) (t := t) (zero_lt_one.trans ha) hR zero_lt_one
  have hAB (a : ℝ) (h : a ∈ Ioc 0 1) :
      absDist P U Z ≤ (N₁+B₁+T₁+T₂) + windowSmallMarkError N P α β R t a +
        absDist P (fun ω => detMarkIntegral α B (Ioi a) (N ω)) Z := by
    let M := fun ω => compensatedM α β a b R t t (N ω)
    let X := fun ω => detMarkIntegral α H (Ioc a b) (N ω)
    let Y := fun ω => detMarkIntegral α B (Ioc a b) (N ω)
    let W := fun ω => detMarkIntegral α B (Ioi a) (N ω)
    have hh := integrable_mark_band (b := b) ha h.1
    have hiM : Integrable M P := (compensatedM_uniform_L1 hN ha hβ hβ1 h.1 h.2 hb hR ht.le le_rfl hp hp2 hpd hlog).1
    have hiX : Integrable X P := detMarkIntegral_integrable measurable_heatStableAmplitude measurableSet_Ioc hN (integrable_markAmplitude hiH hh)
    have hiY : Integrable Y P := detMarkIntegral_integrable measurable_sharpStableAmplitude measurableSet_Ioc hN (integrable_markAmplitude hiB hh)
    have hiW : Integrable W P := detMarkIntegral_integrable measurable_sharpStableAmplitude measurableSet_Ioi hN (integrable_markAmplitude hiB (integrable_mark_above ha h.1))
    have eq : absDist P Y W = ∫ ω, |detMarkIntegral α B (Ioi b) (N ω)| ∂P := by
      unfold absDist
      apply integral_congr_ae
      filter_upwards [ae_detMarkIntegral_band_tail hN ha measurable_sharpStableAmplitude hiB h.1 (h.2.trans hb)] with ω hω
      dsimp only [Y,W]; rw [← hω,show detMarkIntegral α B (Ioc a b) (N ω) - (detMarkIntegral α B (Ioc a b) (N ω) + detMarkIntegral α B (Ioi b) (N ω)) = -detMarkIntegral α B (Ioi b) (N ω) by ring,abs_neg]
    have h₁ : absDist P U M ≤ windowSmallMarkError N P α β R t a + T₁ :=
      fullWindowAverage_cutoff_error hN ha (hp.trans hp2) hpdα hβ hR ht.le h.1 (h.2.trans hb)
    have h₂ : absDist P M X ≤ N₁ := same_noise_nonlinear_remainder hN hd ha hp hp2 hpd hβ hβ1 h.1 h.2 hb hlog hR ht.le
    have h₃ : absDist P X Y ≤ B₁ := same_noise_boundary hN hd ha (hp.trans hp2) h.1 hR ht measurableSet_Ioc Ioc_subset_Ioi_self
    have h₄ : absDist P Y W ≤ T₂ := eq.le.trans (sharpNoise_tail_bound hN ha hR ht.le (zero_lt_one.trans_le hb))
    linarith only [h₁,h₂,h₃,h₄,absDist_triangle hiU hiM hZ.integrable,absDist_triangle hiM hiX hZ.integrable,
      absDist_triangle hiX hiY hZ.integrable,absDist_triangle hiY hiW hZ.integrable]
  have hsmall := windowSmallMarkError_tendsto (R := R) hN ha (hp.trans hp2) hpdα hβ.le ht.le
  have h := (hsmall.const_add (N₁+B₁+T₁+T₂)).add (absDist_cutoff_limit measurable_sharpStableAmplitude hZ)
  simp only [add_zero] at h
  have hfin : absDist P U Z ≤ N₁+B₁+T₁+T₂ := le_of_tendsto_of_tendsto tendsto_const_nhds h (by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with a ha' ha1 using hAB a ⟨ha',le_of_lt ha1⟩)
  apply hfin.trans_eq
  dsimp only [N₁,B₁,T₁,T₂]; ring

end StablePAM.SectionFour
