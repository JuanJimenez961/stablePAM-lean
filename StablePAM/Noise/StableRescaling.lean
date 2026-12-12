import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import StablePAM.Noise.StableLawRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Identification of the limiting lattice characteristic exponent in the standard stable convention. -/
open MeasureTheory Real Complex
namespace StablePAM

private lemma stable_cos_neg {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    Real.cos (Real.pi*α/2) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- The limit exponent of the lattice construction uses Lévy scale 1/α.
Rescaling its argument gives the scale-one characteristic function. -/
theorem exists_standardStableLaw_of_lattice_limit {α : ℝ} (ha : 1 < α) (ha2 : α < 2)
    (ν : ProbabilityMeasure ℝ)
    (hν : ∀ t : ℝ, charFun (ν : Measure ℝ) t = Complex.exp ((-((t:ℂ)*Complex.I))^(α:ℂ)/(α:ℂ))) :
    ∃ μ : ProbabilityMeasure ℝ, IsStandardStableLaw α (μ : Measure ℝ) := by
  let θ := Real.pi*α/2
  let k := (α/(-Real.cos θ))^(1/α)
  have hc : Real.cos θ < 0 := stable_cos_neg ha ha2
  have ha0 := zero_lt_one.trans ha
  have hpos : 0 < α/(-Real.cos θ) := div_pos ha0 (neg_pos.mpr hc)
  have hk : 0 < k := Real.rpow_pos_of_pos hpos _
  have hka : k^α = α/(-Real.cos θ) := by
    dsimp only [k]
    rw [← Real.rpow_mul hpos.le,one_div_mul_cancel ha0.ne',Real.rpow_one]
  refine ⟨ν.map (fun x => k*x),?_⟩
  intro t
  change charFun ((ν : Measure ℝ).map (k * ·)) t = _
  rw [charFun_map_mul,hν]
  apply congrArg Complex.exp
  let z : ℂ := -(((k*t : ℝ):ℂ)*Complex.I)
  have hnorm : ‖z‖ = k*|t| := by simp [z,abs_mul,abs_of_pos hk]
  have hre : (z^(α:ℂ)).re = k^α*|t|^α*Real.cos θ := by
    rw [Complex.cpow_ofReal_re,hnorm,Real.mul_rpow hk.le (abs_nonneg _)]
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · have he : z = (((-(k*t) : ℝ):ℂ)*Complex.I) := by simp [z]
      rw [he,Complex.arg_real_mul _ (neg_pos.mpr (mul_neg_of_pos_of_neg hk ht)),Complex.arg_I]
      dsimp [θ]; ring_nf
    · simp [Real.zero_rpow ha0.ne']
    · have he : z = ((k*t : ℝ):ℂ)*(-Complex.I) := by simp [z]
      rw [he,Complex.arg_real_mul _ (mul_pos hk ht),Complex.arg_neg_I,neg_mul,Real.cos_neg]
      dsimp [θ]; ring_nf
  have him : (z^(α:ℂ)).im = -(k^α*|t|^α*Real.sign t*Real.sin θ) := by
    rw [Complex.cpow_ofReal_im,hnorm,Real.mul_rpow hk.le (abs_nonneg _)]
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · have he : z = (((-(k*t) : ℝ):ℂ)*Complex.I) := by simp [z]
      rw [he,Complex.arg_real_mul _ (neg_pos.mpr (mul_neg_of_pos_of_neg hk ht)),Complex.arg_I,Real.sign_of_neg ht]
      dsimp [θ]; ring_nf
    · simp [Real.zero_rpow ha0.ne']
    · have he : z = ((k*t : ℝ):ℂ)*(-Complex.I) := by simp [z]
      rw [he,Complex.arg_real_mul _ (mul_pos hk ht),Complex.arg_neg_I,neg_mul,Real.sin_neg,Real.sign_of_pos ht]
      dsimp [θ]; ring_nf
  change z^(α:ℂ)/(α:ℂ) = _
  apply Complex.ext
  · simp only [Complex.div_ofReal_re,hre,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,hka]
    field_simp [ha0.ne',hc.ne]
  · simp only [Complex.div_ofReal_im,him,Complex.add_im,Complex.neg_im,Complex.ofReal_im,
      neg_zero,zero_add,Complex.mul_I_im,Complex.ofReal_re,hka,Real.tan_eq_sin_div_cos]
    change -(α / -Real.cos θ * |t| ^ α * Real.sign t * Real.sin θ) / α =
      |t| ^ α * Real.sign t * (Real.sin θ / Real.cos θ)
    field_simp [ha0.ne',hc.ne]

end StablePAM
