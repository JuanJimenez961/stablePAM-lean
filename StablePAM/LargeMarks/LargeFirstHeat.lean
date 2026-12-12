import StablePAM.Moments.HeatChaosConvolution
import StablePAM.Comparison.RetainedMarks

/-! Exact space-time and mark factors for the critical moment of one large-mark insertion. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

/-- The flat heat-kernel integral at order one. The singularity at the upper
time endpoint is integrable precisely in the stated range. -/
theorem lintegral_heat_pow_flat {d : ℕ} {p t : ℝ} (hp : 0 < p) (hγ : 0 < heatChaosGamma d p)
    (ht : 0 ≤ t) (x : Fin d → ℝ) :
    (∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y ^ p) =
      ENNReal.ofReal (heatChaosHp d p * t^(heatChaosGamma d p) / heatChaosGamma d p) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow hγ.ne']
  let γ := heatChaosGamma d p
  have htime := lintegral_scaled_beta (u := 1) (v := γ) zero_lt_one hγ ht
  have hratio : Real.Gamma γ / Real.Gamma (1+γ) = 1 / γ := by
    rw [add_comm (1:ℝ), Real.Gamma_add_one hγ.ne']
    have hg0 : (Real.Gamma γ) ≠ 0 := (Real.Gamma_pos_of_pos (show 0 < γ from hγ)).ne'
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp [hg0, hγ0]
    exact mul_comm _ _
  simp only [sub_zero, sub_self, Real.rpow_zero, one_mul, Real.Gamma_one,
    show 1+γ-1=γ by ring, hratio] at htime
  have hspace (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∫⁻ y, heat (t-s) x y ^ p) = ENNReal.ofReal (heatChaosHp d p) * ENNReal.ofReal ((t-s)^(γ-1)) := by
    simp_rw [heat_rpow_eq_rescaled hp (sub_pos.mpr hs.2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heat_lintegral_eq_one (div_pos (sub_pos.mpr hs.2) hp),
      mul_one, ENNReal.ofReal_mul (heatChaosHp_pos hp).le]
  rw [setLIntegral_congr_fun measurableSet_Ioo hspace, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htime,
    ← ENNReal.ofReal_mul (heatChaosHp_pos hp).le]
  congr 1
  ring

/-- Integrating the critical profile against the large-band intensity separates
the exact mark budget from the flat space-time factor. -/
theorem lintegral_first_large_heat {d : ℕ} {α β b t : ℝ} (ha : 0 < α)
    (hγ : 0 < heatChaosGamma d α) (hβ : 0 ≤ β) (hb : 1 ≤ b) (ht : 0 ≤ t) (x : Fin d → ℝ) :
    (∫⁻ z : Atom (Fin d → ℝ), (if 0 < z.1 ∧ z.1 < t then
      weightAll β z.2.2 ^ α * heat (t-z.1) x z.2.1 ^ α else 0)
      ∂(intensity d α).restrict (markSet (Ioc 1 b))) =
      ENNReal.ofReal (α * β^α * Real.log b) *
        ENNReal.ofReal (heatChaosHp d α * t^(heatChaosGamma d α) / heatChaosGamma d α) := by
  have hband : (∫⁻ z in Ioc 1 b, weightAll β z ^ α ∂levyMeasure α) =
      ENNReal.ofReal (α * β^α * Real.log b) := by
    have h := critical_mark_band ha hβ zero_lt_one hb
    rw [div_one] at h
    rw [← h]
    have H (z : ℝ) : weight β 1 b z ^ α =
        (Ioc 1 b).indicator (fun u => weightAll β u ^ α) z := by
      by_cases hz : z ∈ Ioc 1 b <;> simp [weight,weightAll,hz,ENNReal.zero_rpow_of_pos ha]
    simp_rw [H]
    rw [lintegral_indicator measurableSet_Ioc]
  rw [intensity_restrict_markSet, lintegral_intensity (fun z => weightAll β z ^ α) 0
    ((measurable_weightAll β).pow_const α) (G := fun v => heat (t-v.1) x v.2 ^ α) ((measurable_heat.comp (show Measurable (fun v : ℝ × (Fin d → ℝ) => (t-v.1,x,v.2)) by fun_prop)).pow_const α) t,
    hband, lintegral_heat_pow_flat ha hγ ht x]

end StablePAM
