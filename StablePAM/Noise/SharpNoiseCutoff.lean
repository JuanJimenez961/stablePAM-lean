import StablePAM.Windows.WindowNoiseBoundary
import StablePAM.Windows.WindowCutoffRemoval

/-! Same-noise error when large marks are discarded from a sharp stable integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

theorem ae_detMarkIntegral_band_tail (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    {g : SpaceTime d → ℝ} (hg : Measurable g) (hi : Integrable g) {a b : ℝ} (hcut : 0 < a) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, detMarkIntegral α g (Ioc a b) (N ω)+detMarkIntegral α g (Ioi b) (N ω) =
      detMarkIntegral α g (Ioi a) (N ω) := by
  have hA := integrable_markAmplitude hi (integrable_mark_band ha hcut (b := b))
  have hB := integrable_markAmplitude hi (integrable_mark_above ha (hcut.trans_le hab))
  filter_upwards [ae_integrable_deterministic hN (measurable_markAmplitude hg measurableSet_Ioc) hA,
    ae_integrable_deterministic hN (measurable_markAmplitude hg measurableSet_Ioi) hB] with ω hωa hωb
  have he (w : Atom (Fin d → ℝ)) : markAmplitude g (Ioc a b) w + markAmplitude g (Ioi b) w = markAmplitude g (Ioi a) w := by
    unfold markAmplitude; simp only [indicator,mem_Ioc,mem_Ioi]
    split_ifs <;> simp_all <;> grind
  rw [detMarkIntegral,detMarkIntegral,← compInt_add (G₁ := fun z _ => markAmplitude g (Ioc a b) z)
    (G₂ := fun z _ => markAmplitude g (Ioi b) z) hωa hωb hA hB]
  simp only [he,detMarkIntegral]

namespace SectionFour
variable {t R : ℝ}

theorem sharpNoise_tail_bound (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    (hR : 0 < R) (ht : 0 ≤ t) {b : ℝ} (hb : 0 < b) :
    (∫ ω, |detMarkIntegral α (sharpStableAmplitude d α R t) (Ioi b) (N ω)| ∂P) ≤
      (2*(α/(α-1))*(2:ℝ)^d*t)*(R^((d:ℝ)/α)/b)^(α-1) := by
  let B := sharpStableAmplitude d α R t
  let k := R^(-(d:ℝ)/α)
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hα := zero_lt_one.trans ha
  have hm : Measurable B := measurable_sharpStableAmplitude
  have hi : Integrable B := by simpa only [Real.rpow_one] using integrable_sharpStableAmplitude_rpow (d := d) (t := t) hα hR zero_lt_one
  have hI := detMarkIntegral_integrable hm measurableSet_Ioi hN (integrable_markAmplitude hi (integrable_mark_above ha hb))
  have H := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G := fun w _ => markAmplitude B (Ioi b) w) ((measurable_markAmplitude hm measurableSet_Ioi).comp measurable_fst)
    (fun _ _ h => (h trivial).elim) (fun _ _ _ _ => rfl)
  simp only [lintegral_const,measure_univ,mul_one] at H
  have he := lintegral_markAmplitude_power hm measurableSet_Ioi (Ioi_subset_Ioi hb.le)
    (sharpStableAmplitude_nonneg hR.le) (show 0 < (1:ℝ) by norm_num) α
  simp only [ENNReal.rpow_one,Real.rpow_one] at he
  rw [he,lintegral_levy_large_one ha hb] at H
  have hvol : (∫⁻ q, ENNReal.ofReal (B q)) = ENNReal.ofReal (k*t*(2*R)^d) := by
    let S : Set (SpaceTime d) := (Ioo 0 t) ×ˢ Icc (fun _ => -R) (fun _ => R)
    have eq (q : SpaceTime d) : ENNReal.ofReal (B q) = S.indicator (fun _ => ENNReal.ofReal k) q := by
      change ENNReal.ofReal (S.indicator (fun _ => k) q) = _
      by_cases h : q ∈ S
      · rw [indicator_of_mem h,indicator_of_mem h]
      · rw [indicator_of_notMem h,indicator_of_notMem h,ENNReal.ofReal_zero]
    simp_rw [eq]
    rw [lintegral_indicator_const (measurableSet_Ioo.prod measurableSet_Icc)]
    change ENNReal.ofReal k*((volume : Measure ℝ).prod volume) S = _
    rw [show ((volume : Measure ℝ).prod volume) S = volume (Ioo 0 t)*volume (Icc (fun _ : Fin d => -R) (fun _ => R)) from Measure.prod_prod ..,
      Real.volume_Ioo,sub_zero,Real.volume_Icc_pi,show R - -R = 2*R by ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R),← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul hk]
    congr 1; ring
  rw [hvol] at H
  have hfac : R^(-(d:ℝ)/α)*R^d = (R^((d:ℝ)/α))^(α-1) := by
    rw [← Real.rpow_natCast R d,← Real.rpow_add hR,← Real.rpow_mul hR.le]; congr 1; field_simp; ring
  have hbpow : b^(1-α) = (b^(α-1))⁻¹ := by rw [← Real.rpow_neg hb.le]; congr 1; ring
  have hright : (2:ℝ≥0∞)*(ENNReal.ofReal (k*t*(2*R)^d)*ENNReal.ofReal (α/(α-1)*b^(1-α))) =
      ENNReal.ofReal ((2*(α/(α-1))*(2:ℝ)^d*t)*(R^((d:ℝ)/α)/b)^(α-1)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    congr 1; dsimp only [k]
    rw [mul_pow,Real.div_rpow (Real.rpow_nonneg hR.le _) hb.le,hbpow]
    linear_combination (norm := ring_nf) (2*(α/(α-1))*(2:ℝ)^d*t*(b^(α-1))⁻¹)*hfac
  have habs : ENNReal.ofReal (∫ ω, |detMarkIntegral α B (Ioi b) (N ω)| ∂P) =
      ∫⁻ ω, ‖detMarkIntegral α B (Ioi b) (N ω)‖ₑ ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _ => abs_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity [sub_pos.mpr ha])).mp
  rw [habs]
  exact H.trans_eq hright

end SectionFour
end StablePAM
