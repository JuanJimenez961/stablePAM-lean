import StablePAM.Blocks.PairsOfMarks
import StablePAM.Comparison.ComparisonMarks

/-! Evaluation of the Lévy intensity of the two-mark event. -/
open MeasureTheory Real Set
open scoped ENNReal
namespace StablePAM

/-- Admissible scaled marks; a lower endpoint can be omitted since it has zero intensity. -/
noncomputable def pairMarkSet (A σ : ℝ) : Set (ℝ × ℝ) :=
  ((Ioc (A^(1/4:ℝ)) (A^(3/4:ℝ))) ×ˢ (Ioc (A^(1/4:ℝ)) (A^(3/4:ℝ)))) ∩
    {w | σ*A < w.1*w.2}

lemma measurableSet_pairMarkSet (A σ : ℝ) : MeasurableSet (pairMarkSet A σ) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).inter
    (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd))

theorem levy_pairMarkSet {α A : ℝ} (ha : 0<α) (hA : 1<A) (σ : ℝ) :
    ((levyMeasure α).prod (levyMeasure α)) (pairMarkSet A σ)
      = ENNReal.ofReal (α^2 * pairMarkIntegral α A σ) := by
  classical
  let l := A^(1/4:ℝ)
  let h := A^(3/4:ℝ)
  let J := Ioc l h
  let H : Set (ℝ × ℝ) := {w | σ*A<w.1*w.2}
  let V : Measure ℝ := volume.restrict J
  let D := fun x : ℝ => ENNReal.ofReal (α*x^(-1-α))
  let G := fun w : ℝ × ℝ => if w∈H then (w.1*w.2)^(-1-α) else 0
  have hl : 0<l := Real.rpow_pos_of_pos (zero_lt_one.trans hA) _
  have hlh : l≤h := Real.rpow_le_rpow_of_exponent_le hA.le (by norm_num)
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hH : MeasurableSet H := measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hG : Measurable G := Measurable.ite hH (by fun_prop) measurable_const
  have hlev : (levyMeasure α).restrict J = V.withDensity D := by
    rw [levyMeasure,restrict_withDensity hJ,Measure.restrict_restrict hJ,
      inter_eq_left.mpr (show J ⊆ Ioi 0 from fun x hx => hl.trans hx.1)]
  have hfin : IsFiniteMeasure V := ⟨by simp [V,J]⟩
  have aeJ : ∀ᵐ w ∂V.prod V, w∈J ×ˢ J := by
    rw [show V.prod V = ((volume : Measure ℝ).prod volume).restrict (J ×ˢ J) from Measure.prod_restrict ..]
    exact ae_restrict_mem (hJ.prod hJ)
  have hpos : 0 ≤ᵐ[V.prod V] G := aeJ.mono fun w hw => by
    dsimp [G]; split_ifs <;> first | exact Real.rpow_nonneg (mul_nonneg (hl.le.trans hw.1.1.le) (hl.le.trans hw.2.1.le)) _ | rfl
  have hi : Integrable G (V.prod V) := (integrable_const ((l*l)^(-1-α))).mono' hG.aestronglyMeasurable (by
    filter_upwards [aeJ,hpos] with w hw hpos
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    dsimp [G]; split_ifs
    · exact Real.rpow_le_rpow_of_nonpos (mul_pos hl hl) (mul_le_mul hw.1.1.le hw.2.1.le hl.le (hl.le.trans hw.1.1.le)) (by linarith)
    · exact Real.rpow_nonneg (mul_nonneg hl.le hl.le) _)
  have hgint : ∫ w, G w ∂V.prod V = pairMarkIntegral α A σ := by
    rw [integral_prod _ hi,pairMarkIntegral,intervalIntegral.integral_of_le hlh]
    apply setIntegral_congr_fun hJ; intro x hx
    change (∫ y in J, G (x,y)) = ∫ y in l..h, G (x,y)
    rw [intervalIntegral.integral_of_le hlh]
  have hev : (∫⁻ w in H, D w.1*D w.2 ∂V.prod V)
      = ENNReal.ofReal (α^2) * ∫⁻ w, ENNReal.ofReal (G w) ∂V.prod V := by
    rw [← lintegral_indicator hH,← lintegral_const_mul _ hG.ennreal_ofReal]
    apply lintegral_congr_ae; filter_upwards [aeJ] with w hw
    have hx := (hl.trans hw.1.1).le; have hy := (hl.trans hw.2.1).le
    by_cases H' : w∈H
    · simp only [indicator_of_mem H',G,ite_true,D,H']
      rw [← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.rpow_nonneg hx _)),
        ← ENNReal.ofReal_mul (sq_nonneg α),Real.mul_rpow hx hy]; congr 1; ring
    · simp [G,H']
  change ((levyMeasure α).prod (levyMeasure α)) ((J ×ˢ J)∩H)=_
  rw [inter_comm,← Measure.restrict_apply hH,← Measure.prod_restrict,hlev,
    prod_withDensity hD hD,withDensity_apply _ hH,hev,← ofReal_integral_eq_lintegral_ofReal hi hpos,
    ← ENNReal.ofReal_mul (sq_nonneg α),hgint]

end StablePAM
