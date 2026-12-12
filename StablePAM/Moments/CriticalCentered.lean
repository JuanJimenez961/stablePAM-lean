import StablePAM.Moments.CriticalCutoffMoment
import StablePAM.Comparison.RetainedCoefficients
import StablePAM.Moments.CenteredMoments

/-! Centered critical moments for the large-mark integral in the full
cutoff equation. The constant is uniform in both cutoffs and the coupling. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM.SectionFour
attribute [local irreducible] sol
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b p T : ℝ}

noncomputable def criticalConvolutionCost (d : ℕ) (α p T : ℝ) : ℝ :=
  α*(2^α/(2-α) + 2^(α+1)/(α-1)) *
    (4 * Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1 * T)) * timeCost d α T

/-- The moment of the compensated (1,b] integral, with the full (a,b]
solution in its integrand, is of order α β^α log b. -/
theorem critical_large_integral_centered (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (hlog : α * β ^ α * Real.log b ≤ 1) (q : ℝ × (Fin d → ℝ)) (ht : q.1 ≤ T) :
    ∫⁻ ω, ‖compInt (fieldLink (weight β 1 b) 0 q
      (profileVersion α (weight β a b) 0 (fun _ => 1) (mass α β a b)))
      (intensity d α) (N ω)‖ₑ ^ α ∂P ≤
      ENNReal.ofReal (criticalConvolutionCost d α p T) * ENNReal.ofReal (α * β ^ α * Real.log b) := by
  let F := profileVersion (d := d) α (weight β a b) 0 (fun _ => 1) (mass α β a b)
  let C := 4 * Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1 * T)
  let B := α*(2^α/(2-α) + 2^(α+1)/(α-1))
  have hα0 := zero_lt_one.trans hα
  have ha2 := hp.trans hp2
  have haD : (d:ℝ)*(α-1)/2 < 1 := lt_of_le_of_lt (by gcongr) hd
  have hF : Measurable (uncurry F) := measurable_profileVersion α (measurable_weight β a b) 0 _ measurable_const
  have hnorm (u : ℝ × (Fin d → ℝ)) : ∀ᵐ ω ∂P, ‖F u (N ω)‖ₑ ≤ cutoffSol α β a b (N ω) u := by
    filter_upwards [ae_finitize_eq hN] with ω he
    simp only [F,profileVersion,he,cutoffSol,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal_le]
  have hfirst := lintegral_fieldLink_profile_ne_top hN (measurable_weight β a b) (isHarmonic_one 0)
    (mass_nonneg hα hβ ha (ha1.trans hb)) (lintegral_weight hα hβ ha (ha1.trans hb)) q one_ne_top
  have hint : (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β 1 b) 0 q F z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top hfirst
    apply lintegral_mono
    intro ω
    apply lintegral_mono
    intro z
    by_cases hz : z.2.2 ∈ Ioc 1 b
    · simp [fieldLink,link,weight,hz, show z.2.2 ∈ Ioc a b from ⟨ha1.trans_lt hz.1,hz.2⟩,F]
    · simp [fieldLink,link,weight,hz,ite_self]
  have hbd := lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    MeasurableSet.univ (measurable_fieldLink (measurable_weight β 1 b) 0 q hF) (by simp)
    (isPredictableFun_fieldLink _ _ _ (profileVersion_add_dirac α _ 0 _ _)) hint hα ha2
  have hm (s : ℝ) (hs : s ∈ Ioo 0 q.1) (y : Fin d → ℝ) :
      (∫⁻ ω, ‖F (s,y) (N ω)‖ₑ ^ α ∂P) ≤ ENNReal.ofReal C :=
    (lintegral_mono_ae ((hnorm (s,y)).mono fun ω h => ENNReal.rpow_le_rpow h hα0.le)).trans
      (critical_field_uniform hN hα hβ hβ1 ha ha1 hb hp hp2 hd hlog (s,y) hs.1.le (hs.2.le.trans ht))
  have hconv : (∫⁻ s in Ioo 0 q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ α * ∫⁻ ω, ‖F (s,y) (N ω)‖ₑ ^ α ∂P) ≤
      ENNReal.ofReal (timeCost d α T) * ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ s in Ioo 0 q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ α * ENNReal.ofReal C := by
        exact setLIntegral_mono' measurableSet_Ioo fun s hs => lintegral_mono fun y => mul_le_mul' le_rfl (hm s hs y)
      _ ≤ _ := by
        simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' (flat_cost hα haD q ht) le_rfl
  have hmark := critical_mark_band hα0 hβ zero_lt_one hb
  rw [div_one] at hmark
  have hpow := lintegral_fieldLink_le (N := N) (P := P) (α := α) (measurable_weight β 1 b) 0 q hF hα0
  rw [hmark] at hpow
  apply hbd.trans ((mul_le_mul' le_rfl (hpow.trans (mul_le_mul' le_rfl hconv))).trans ?_)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ENNReal.ofReal B * (_ * (_ * ENNReal.ofReal C)) ≤ ENNReal.ofReal (B*C*timeCost d α T) * _
  rw [ENNReal.ofReal_mul (mul_nonneg hB hC),ENNReal.ofReal_mul hB]
  exact le_of_eq (by ac_rfl)

/-- For a field driven solely by the large band this is the full centered
critical estimate, including the endpoint b = 1. -/
theorem critical_large_field_centered (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hb : 1 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1)
    (hlog : α * β ^ α * Real.log b ≤ 1) (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    ∫⁻ ω, ‖(cutoffSol α β 1 b (N ω) q).toReal-1‖ₑ ^ α ∂P ≤
      ENNReal.ofReal (criticalConvolutionCost d α p T) * ENNReal.ofReal (α * β ^ α * Real.log b) := by
  have he := ae_compInt_profile hN (measurable_weight β 1 b) (isHarmonic_one 0)
    (mass_nonneg hα hβ zero_lt_one hb) (lintegral_weight hα hβ zero_lt_one hb) q hq one_ne_top
  have H := critical_large_integral_centered hN hα hβ hβ1 zero_lt_one le_rfl hb hp hp2 hd hlog q ht
  apply le_trans (le_of_eq (lintegral_congr_ae ?_)) H
  filter_upwards [he] with ω e
  simp only [e,ENNReal.toReal_one,cutoffSol]

end StablePAM.SectionFour
