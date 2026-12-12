import Mathlib.MeasureTheory.Integral.Prod

/-! Wasserstein distance for laws on the real line, with the coupling convention of the manuscript. -/
open MeasureTheory ENNReal
namespace StablePAM

/-- The infimal expected absolute difference over all joint laws with the specified marginals. -/
noncomputable def wassersteinOne (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (ℝ × ℝ) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ z, ENNReal.ofReal |z.1-z.2| ∂π.val

theorem wassersteinOne_map_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    wassersteinOne (P.map X) (P.map Y) ≤ ∫⁻ ω, ENNReal.ofReal |X ω-Y ω| ∂P := by
  let F := fun ω => (X ω,Y ω)
  have hF : Measurable F := hX.prodMk hY
  have hc : (P.map F).map Prod.fst = P.map X ∧ (P.map F).map Prod.snd = P.map Y := by
    rw [Measure.map_map measurable_fst hF,Measure.map_map measurable_snd hF]
    exact ⟨rfl,rfl⟩
  let J := fun π : Measure (ℝ × ℝ) => ∫⁻ z, ENNReal.ofReal |z.1-z.2| ∂π
  let γ : {π : Measure (ℝ × ℝ) // π.map Prod.fst = P.map X ∧ π.map Prod.snd = P.map Y} := ⟨P.map F,hc⟩
  have h := iInf_le (fun π : {π : Measure (ℝ × ℝ) // π.map Prod.fst = P.map X ∧ π.map Prod.snd = P.map Y} => J π.val) γ
  have hcost : J (P.map F) = ∫⁻ ω, ENNReal.ofReal |X ω-Y ω| ∂P :=
    lintegral_map (μ := P) (f := fun z : ℝ × ℝ => ENNReal.ofReal |z.1-z.2|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))) hF
  exact h.trans_eq hcost

/-- Every unit-Lipschitz observable gives a lower bound on the transport cost. -/
theorem lipschitz_integral_le_wassersteinOne {μ ν : Measure ℝ}
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hi : Integrable f μ) (hj : Integrable f ν) :
    ENNReal.ofReal |(∫ x, f x ∂μ) - ∫ y, f y ∂ν| ≤ wassersteinOne μ ν := by
  apply le_iInf
  rintro ⟨π,h₁,h₂⟩
  change ENNReal.ofReal _ ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1-z.2| ∂π
  have hm := hf.continuous.measurable
  rw [← h₁] at hi ⊢
  rw [← h₂] at hj ⊢
  have hA := (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
  have hB := (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp hj
  simp only [Function.comp_def] at hA hB
  rw [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,← integral_sub hA hB]
  calc
    _ ≤ ENNReal.ofReal (∫ z, |f z.1-f z.2| ∂π) :=
      ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ = _ := ofReal_integral_eq_lintegral_ofReal (hA.sub hB).abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ _ := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hf.dist_le_mul z.1 z.2)

/-- Dilating the same real law by two nonnegative numbers gives an exact distance. -/
theorem wassersteinOne_dilates (μ : Measure ℝ) (hμ : Integrable (fun x : ℝ => x) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    wassersteinOne (μ.map (a*·)) (μ.map (b*·)) = ENNReal.ofReal (|a-b| * ∫ x, |x| ∂μ) := by
  have hm (r : ℝ) : Measurable (r*·) := measurable_const.mul measurable_id
  have he (r : ℝ) : (fun x : ℝ => |r*x|) = fun x => |r| * |x| := by funext; apply abs_mul
  have hi (r : ℝ) : Integrable (fun x : ℝ => |x|) (μ.map (r*·)) := by
    apply (integrable_map_measure (by fun_prop) (hm r).aemeasurable).mpr
    simpa only [Function.comp_def,he] using hμ.abs.const_mul |r|
  have hE (r : ℝ) (hr : 0 ≤ r) : (∫ x, |x| ∂μ.map (r*·)) = r*∫ x, |x| ∂μ := by
    rw [integral_map (hm r).aemeasurable (by fun_prop),he,integral_const_mul,abs_of_nonneg hr]
  apply le_antisymm
  · have h := wassersteinOne_map_le μ (hm a) (hm b)
    simp_rw [← sub_mul,abs_mul] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (hμ.abs.const_mul |a-b|)
      (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (abs_nonneg x)),integral_const_mul] at h
    exact h
  · have h := lipschitz_integral_le_wassersteinOne (f := fun x : ℝ => |x|)
      (LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y) (hi a) (hi b)
    rw [hE a ha,hE b hb,← sub_mul,abs_mul,abs_of_nonneg (integral_nonneg fun x : ℝ => abs_nonneg x)] at h
    exact h

end StablePAM
