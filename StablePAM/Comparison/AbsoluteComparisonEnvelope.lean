import StablePAM.Noise.StandardStableLaw
import StablePAM.Comparison.ComparisonTime

/-! A uniform time envelope for the absolute-value generator in the actual window clock. -/
open MeasureTheory Set ENNReal Function
open scoped NNReal
namespace StablePAM.SectionFour

theorem measurable_windowClockScale (d : ℕ) (α c R t : ℝ) :
    Measurable (windowClockScale d α c R t) := by
  have hg : Measurable (windowClockDensity d α R t) := by
    unfold windowClockDensity
    exact Measurable.ite measurableSet_Ioo
      (((WindowFubini.phi_meas (WindowFubini.boxMeasure d R) t).pow_const α).lintegral_prod_right'.ennreal_toReal.div_const _) measurable_const
  let F := fun v : ℝ × ℝ => if v.2 ∈ Ioo v.1 t then windowClockDensity d α R t v.2 else 0
  have hs : MeasurableSet {v : ℝ × ℝ | v.2 ∈ Ioo v.1 t} := by
    change MeasurableSet ({v : ℝ × ℝ | v.1 < v.2} ∩ {v | v.2 < t})
    exact (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  have hF : Measurable F := Measurable.ite hs (hg.comp measurable_snd) measurable_const
  have he (s : ℝ) : (∫ r, F (s,r)) = ∫ r in Ioo s t, windowClockDensity d α R t r :=
    by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae; apply ae_of_all; intro z
      by_cases hz : z ∈ Ioo s t
      · simp only [F,ite_eq_left hz,indicator_of_mem hz]
      · simp only [F,ite_eq_right hz,indicator_of_notMem hz]
  have hi := hF.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  simp_rw [he] at hi
  exact (measurable_const.mul hi).pow_const _

private theorem absWeight_nonneg (α u : ℝ) : 0 ≤ absoluteGeneratorWeight α u := by
  unfold absoluteGeneratorWeight
  split_ifs with h
  · exact Real.rpow_nonneg (neg_nonneg.mpr h.le) _
  · rfl

private theorem weight_dilate {α σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    absoluteGeneratorWeight α (σ*u) = σ^(1-α) * absoluteGeneratorWeight α u := by
  by_cases hu : u < 0
  · simp only [absoluteGeneratorWeight,ite_eq_left hu,ite_eq_left (mul_neg_of_pos_of_neg hσ hu),← mul_neg]
    exact Real.mul_rpow hσ.le (neg_nonneg.mpr hu.le)
  · simp [absoluteGeneratorWeight,hu,not_lt.mpr (mul_nonneg hσ.le (not_lt.mp hu))]

private theorem absoluteWeight_unit_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ≥0}
    (hμ : μ ≤ (C:ℝ≥0∞) • volume) {α : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, (∫ y, absoluteGeneratorWeight α (x+y) ∂μ) ≤ D := by
  let J := (Ioo (0:ℝ) 1).indicator (fun u : ℝ => u^(1-α))
  have hi : Integrable J volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))
  have hJ (u : ℝ) : 0 ≤ J u := by
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · simpa [J,h] using Real.rpow_nonneg h.1.le (1-α)
    · simp [J,h]
  let B := ∫ u, J u
  have hB : 0 ≤ B := integral_nonneg hJ
  refine ⟨1+C*B,by positivity,?_⟩
  intro x
  have hIv := (hi.comp_neg).comp_add_left x
  have hIC := hIv.smul_measure_nnreal (c := C)
  have hIμ := hIC.mono_measure hμ
  have hactual : Integrable (fun y => absoluteGeneratorWeight α (x+y)) μ := by
    simpa only [one_mul] using integrable_absoluteGeneratorWeight hμ ha ha2 zero_lt_one x
  have hlocal (u : ℝ) : absoluteGeneratorWeight α u ≤ 1+J (-u) := by
    rcases lt_or_ge u 0 with hu | hu
    · rw [absoluteGeneratorWeight,ite_eq_left hu]
      by_cases hl : -u < 1
      · rw [show J (-u)=(-u)^(1-α) from indicator_of_mem (show -u ∈ Ioo (0:ℝ) 1 from ⟨neg_pos.mpr hu,hl⟩) _]
        linarith
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp hl) (by linarith)).trans (le_add_of_nonneg_right (hJ _))
    · rw [absoluteGeneratorWeight,ite_eq_right (not_lt.mpr hu)]
      linarith [hJ (-u)]
  have hdom := integral_mono hactual ((integrable_const (1:ℝ)).add hIμ) (fun y => hlocal (x+y))
  have hem := integral_mono_measure hμ (ae_of_all _ fun y => hJ (-(x+y))) hIC
  have hv : (∫ y, J (-(x+y))) = B := (integral_add_left_eq_self (fun y => J (-y)) x).trans (integral_neg_eq_self J volume)
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,hv] at hem
  simp only [Pi.add_apply] at hdom
  rw [integral_add (integrable_const _) hIμ,integral_const,probReal_univ,one_smul] at hdom
  exact hdom.trans (by linarith)

/-- The explicit formula (4.22), extended measurably to all time parameters. -/
noncomputable def absoluteWindowTest (d : ℕ) (α : ℝ) (μ : Measure ℝ) (R t s x : ℝ) : ℝ :=
  2/(α-1) * ∫ y, absoluteGeneratorWeight α (x+windowClockScale d α (stableNormalization α) R t s*y) ∂μ

theorem measurable_absoluteWindowTest {d : ℕ} {α R t : ℝ} (μ : Measure ℝ) [SFinite μ] :
    Measurable (uncurry (absoluteWindowTest d α μ R t)) := by
  have hσ := (measurable_windowClockScale d α (stableNormalization α) R t).comp
    (measurable_fst.comp measurable_fst : Measurable fun v : (ℝ × ℝ) × ℝ => v.1.1)
  have hz : Measurable (fun v : (ℝ × ℝ) × ℝ => v.1.2+windowClockScale d α (stableNormalization α) R t v.1.1*v.2) :=
    (measurable_snd.comp measurable_fst).add (hσ.mul measurable_snd)
  have hW : Measurable (absoluteGeneratorWeight α) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const
  exact measurable_const.mul ((hW.comp hz).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem absoluteWindowTest_nonneg {d : ℕ} {α R t : ℝ} (ha : 1 < α) (μ : Measure ℝ) (s x : ℝ) :
    0 ≤ absoluteWindowTest d α μ R t s x :=
  mul_nonneg (by positivity [sub_pos.mpr ha]) (integral_nonneg fun _ => absWeight_nonneg _ _)

theorem absoluteWindowTest_bound {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (ha : 1 < α) (ha2 : α < 2) :
    let μ : Measure ℝ := standardStableLaw α ha ha2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R ≥ windowClockRadius d α t, ∀ s ∈ Ioo 0 t, ∀ x,
      |absoluteWindowTest d α μ R t s x| ≤ K*(t-s)^(-(α-1)/α) := by
  let μ : Measure ℝ := standardStableLaw α ha ha2
  let hμ := isStandardStableLaw_standardStableLaw ha ha2
  obtain ⟨C,hC⟩ := exists_bounded_density_of_standardStableLaw hμ (zero_lt_one.trans ha)
  obtain ⟨D,hD,hb⟩ := absoluteWeight_unit_bound hC ha ha2
  let c := stableNormalization α
  have hc : 0 < c := stableNormalization_pos ha ha2
  let A := c*(2:ℝ)^(d-1)
  have hA : 0 < A := by dsimp [A]; positivity
  let K := (2/(α-1))*D*A^((1-α)/α)
  refine ⟨K,by dsimp [K]; positivity [sub_pos.mpr ha],?_⟩
  intro R hR s hs x
  let σ := windowClockScale d α c R t s
  have hτ := sub_pos.mpr hs.2
  have hl : (A*(t-s))^(1/α) ≤ σ := by
    rw [Real.mul_rpow hA.le hτ.le]; exact (windowClockScale_bounds hd ha.le hc hR hs.1.le hs.2.le).1
  have hσ : 0 < σ := (Real.rpow_pos_of_pos (mul_pos hA hτ) _).trans_le hl
  have he (y : ℝ) : absoluteGeneratorWeight α (x+σ*y) = σ^(1-α)*absoluteGeneratorWeight α (x/σ+y) := by
    rw [← weight_dilate hσ, mul_add,mul_div_cancel₀ x hσ.ne']
  have hb' : (∫ y, absoluteGeneratorWeight α (x+σ*y) ∂μ) ≤ σ^(1-α)*D := by
    simp_rw [he]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.rpow_nonneg hσ.le _)
  have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (mul_pos hA hτ) _) hl (by linarith : 1-α ≤ 0)
  rw [← Real.rpow_mul (mul_nonneg hA.le hτ.le),Real.mul_rpow hA.le hτ.le,
       show (1/α)*(1-α)=(1-α)/α by ring] at hp
  rw [abs_of_nonneg (absoluteWindowTest_nonneg ha _ _ _)]
  change 2/(α-1)*(∫ y, absoluteGeneratorWeight α (x+σ*y) ∂μ) ≤ _
  apply (mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_right hp hD)) (by positivity [sub_pos.mpr ha])).trans_eq
  dsimp [K]
  rw [show -(α-1)=1-α by ring]
  ring

end StablePAM.SectionFour
