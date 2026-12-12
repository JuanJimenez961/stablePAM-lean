import StablePAM.Solution.Mild
import StablePAM.Moments.GeneralMoment

/-! A uniform real-valued centered `q`-moment of the full stable PAM. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM

/-- A finite explicit admissible value of the manuscript's uniform centered moment `M_q`. -/
theorem uStar_centered_q_moment_bounded {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β B q t : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hb : 0 ≤ β) (hb1 : β ≤ B) (ht : 0 ≤ t) (hq : 1 < q) (hqa : q < α)
    (x : Fin d → ℝ) :
    Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P ∧
    (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ 1 + (8 * Real.exp (levelRate d α B 1 (upperExponent d α) q * t)) := by
  let u (ω : Ω) := uStar α β (N ω) (t,x)
  have hmeas : Measurable u := (measurable_uStar α β).comp (measurable_const.prodMk N.measurable)
  have h0 : ∀ ω, 0 ≤ u ω := fun _ => uStar_nonneg ..
  have hp : 0 < q := by linarith
  have hc : 0 ≤ (8 * Real.exp (levelRate d α B 1 (upperExponent d α) q * t)) := by positivity
  have hee := moments_uniform_bounded_coupling hN ha ha2 hd hq hqa hb hb1 (a := 1) zero_lt_one le_rfl ht le_rfl x
  have hle : (∫⁻ ω, ENNReal.ofReal ((u ω)^q) ∂P) ≤ ENNReal.ofReal ((8 * Real.exp (levelRate d α B 1 (upperExponent d α) q * t))) := by
    apply le_trans _ ((le_add_self : _ ≤ _ + _).trans hee)
    apply le_of_eq; apply lintegral_congr_ae
    filter_upwards [ae_uStar_eq hN ha hb (q := (t,x)) ht] with ω hω
    rw [← ENNReal.ofReal_rpow_of_nonneg (h0 ω) hp.le]; exact congrArg (fun v => ENNReal.ofReal v ^ q) hω
  have hi : Integrable (fun ω => u ω^q) P := (lintegral_ofReal_ne_top_iff_integrable (hmeas.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω => Real.rpow_nonneg (h0 ω) q)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  have hmean : (∫ ω, u ω^q ∂P) ≤ (8 * Real.exp (levelRate d α B 1 (upperExponent d α) q * t)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Real.rpow_nonneg (h0 ω) q) (hmeas.pow_const q).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc)
  have hh (ω) : |u ω-1|^q ≤ 1 + u ω^q := by
    by_cases h : 1 ≤ u ω
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [Real.rpow_le_rpow (sub_nonneg.mpr h) (by linarith : u ω-1 ≤ u ω) hp.le]
    · have h' : |u ω-1| ≤ 1 := abs_le.mpr ⟨by linarith [h0 ω], by linarith⟩
      have H := Real.rpow_le_rpow (abs_nonneg _) h' hp.le
      rw [Real.one_rpow] at H; linarith [Real.rpow_nonneg (h0 ω) q]
  have hI : Integrable (fun ω => |u ω-1|^q) P := ((integrable_const (1:ℝ)).add hi).mono' ((continuous_abs.measurable.comp (hmeas.sub measurable_const)).pow_const q).aestronglyMeasurable (ae_of_all _ fun ω => by simpa only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hh ω)
  refine ⟨hI,(integral_mono hI ((integrable_const (1:ℝ)).add hi) hh).trans ?_⟩
  change (∫ ω, 1 + u ω^q ∂P) ≤ _
  rw [integral_add (integrable_const _) hi]; simpa using hmean

/-- A finite explicit admissible value of the manuscript's uniform centered moment `M_q`. -/
theorem uStar_centered_q_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    {α β q t : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (ha2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hb : 0 ≤ β) (hb1 : β ≤ 1) (ht : 0 ≤ t) (hq : 1 < q) (hqa : q < α)
    (x : Fin d → ℝ) :
    Integrable (fun ω => |uStar α β (N ω) (t,x)-1|^q) P ∧
    (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ 1 + momentConst d α q t :=
  uStar_centered_q_moment_bounded hN ha ha2 hd hb hb1 ht hq hqa x

end StablePAM
