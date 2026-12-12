module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Uniform positivity of the smoothed absolute-value generator, manuscript (4.23). -/

@[expose] public section

open MeasureTheory Set

namespace StablePAM

/-- The one-sided power in the expectation in (4.22). -/
noncomputable def absoluteGeneratorWeight (α u : ℝ) : ℝ :=
  if u < 0 then (-u) ^ (1 - α) else 0

/-- The lower bound obtained by restricting the expectation to the interval [-B,-A]. -/
noncomputable def absoluteGeneratorLowerConstant (μ : Measure ℝ) (α K σHi A B : ℝ) : ℝ :=
  2 / (α - 1) * (K + σHi * B) ^ (1 - α) * μ.real (Icc (-B) (-A))

/-- For any admissible interval, its contribution gives a lower bound for (4.22). -/
theorem absoluteGenerator_interval_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α K σLo σHi A B σ x : ℝ} (hα : 1 < α) (hK : 0 < K) (hLo : 0 < σLo)
    (hA : (K + 1) / σLo < A) (hσLo : σLo ≤ σ) (hσHi : σ ≤ σHi)
    (hx : |x| ≤ K) (hint : Integrable (fun y => absoluteGeneratorWeight α (x + σ * y)) μ) :
    absoluteGeneratorLowerConstant μ α K σHi A B ≤
      2 / (α - 1) * ∫ y, absoluteGeneratorWeight α (x + σ * y) ∂μ := by
  classical
  have hApos : 0 < A := (div_pos (by linarith) hLo).trans hA
  have hKA := (div_lt_iff₀ hLo).mp hA
  have hσ := hLo.trans_le hσLo
  obtain ⟨hxLo, hxHi⟩ := abs_le.mp hx
  let E := Icc (-B) (-A)
  let w := (K + σHi * B) ^ (1 - α)
  have hcomp : ∫ y, E.indicator (fun _ => w) y ∂μ ≤
      ∫ y, absoluteGeneratorWeight α (x + σ * y) ∂μ := by
    apply integral_mono ((integrable_const w).indicator measurableSet_Icc) hint
    intro y
    change E.indicator (fun _ => w) y ≤ absoluteGeneratorWeight α (x + σ * y)
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      have hyLo : A ≤ -y := by linarith [hy.2]
      have hyHi : -y ≤ B := by linarith [hy.1]
      have hpLo := mul_le_mul hσLo hyLo hApos.le hσ.le
      have hpHi := mul_le_mul hσHi hyHi (hApos.le.trans hyLo) (hσ.le.trans hσHi)
      have hone : 1 ≤ -(x + σ * y) := by nlinarith
      have hmax : -(x + σ * y) ≤ K + σHi * B := by nlinarith
      rw [absoluteGeneratorWeight, ite_eq_left (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hmax (by linarith)
    · rw [indicator_of_notMem hy, absoluteGeneratorWeight]
      split_ifs with h
      · exact Real.rpow_nonneg (by linarith) _
      · exact le_rfl
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul] at hcomp
  calc
    absoluteGeneratorLowerConstant μ α K σHi A B = 2 / (α - 1) * (μ.real E * w) := by
      unfold absoluteGeneratorLowerConstant E w
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomp (div_pos (by norm_num) (sub_pos.mpr hα)).le

/-- Manuscript (4.23), from the finite expectation identity (4.22), full support of
the law, and the clock bounds on [t/2,3t/4]. The interval and constant work for all R ≥ R₀. -/
theorem absoluteGenerator_uniform_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (σ : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    {α K t R₀ σLo σHi : ℝ} (hα : 1 < α) (hK : 0 < K) (ht : 0 ≤ t) (hLo : 0 < σLo)
    (hclock : ∀ R ≥ R₀, ∀ s ∈ Icc (t / 2) (3 * t / 4), σLo ≤ σ R s ∧ σ R s ≤ σHi)
    (h421 : ∀ R ≥ R₀, ∀ s ∈ Icc (t / 2) (3 * t / 4), ∀ x, |x| ≤ K →
      Integrable (fun y => absoluteGeneratorWeight α (x + σ R s * y)) μ ∧
      G R s x = 2 / (α - 1) * ∫ y, absoluteGeneratorWeight α (x + σ R s * y) ∂μ) :
    ∃ A B : ℝ, (K + 1) / σLo < A ∧ A < B ∧ 0 < μ.real (Icc (-B) (-A)) ∧
      0 < absoluteGeneratorLowerConstant μ α K σHi A B ∧
      ∀ R ≥ R₀, absoluteGeneratorLowerConstant μ α K σHi A B ≤
        sInf ((fun p : ℝ × ℝ => G R p.1 p.2) ''
          (Icc (t / 2) (3 * t / 4) ×ˢ Icc (-K) K)) := by
  let A := (K + 1) / σLo + 1
  let B := A + 1
  have hA : (K + 1) / σLo < A := by dsimp [A]; linarith
  have hB : A < B := by dsimp [B]; linarith
  have hBpos : 0 < B := ((div_pos (by linarith) hLo).trans hA).trans hB
  have hs₀ : t / 2 ∈ Icc (t / 2) (3 * t / 4) := ⟨le_rfl, by linarith⟩
  have hσ₀ := hclock R₀ le_rfl (t / 2) hs₀
  have hHi : 0 < σHi := (hLo.trans_le hσ₀.1).trans_le hσ₀.2
  have hmass : 0 < μ (Icc (-B) (-A)) :=
    (isOpen_Ioo.measure_pos μ (nonempty_Ioo.mpr (neg_lt_neg hB))).trans_le
      (measure_mono Ioo_subset_Icc_self)
  have hp : 0 < μ.real (Icc (-B) (-A)) :=
    ENNReal.toReal_pos hmass.ne' (measure_ne_top μ _)
  refine ⟨A, B, hA, hB, hp, ?_, ?_⟩
  · unfold absoluteGeneratorLowerConstant
    exact mul_pos (mul_pos (div_pos (by norm_num) (sub_pos.mpr hα))
      (Real.rpow_pos_of_pos (add_pos hK (mul_pos hHi hBpos)) _)) hp
  · intro R hR
    apply le_csInf
    · exact ⟨G R (t / 2) 0, ⟨(t / 2, 0), ⟨hs₀, ⟨by linarith, hK.le⟩⟩, rfl⟩⟩
    · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      have hx' : |x| ≤ K := abs_le.mpr hx
      obtain ⟨hσLo, hσHi⟩ := hclock R hR s hs
      obtain ⟨hint, hG⟩ := h421 R hR s hs x hx'
      change absoluteGeneratorLowerConstant μ α K σHi A B ≤ G R s x
      rw [hG]
      exact absoluteGenerator_interval_lower_bound μ hα hK hLo hA hσLo hσHi hx' hint

end StablePAM
