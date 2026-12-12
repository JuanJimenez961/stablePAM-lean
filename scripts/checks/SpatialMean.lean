import StablePAM.Main.SpatialLawOfLargeNumbers
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open StablePAM StablePAM.WindowFubini

universe u
namespace Cor14Audit
variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t : ℝ}

-- The full-measure event is selected before choosing arbitrary real-valued radius sequences.
theorem all_sample_chosen_sequences (hn : SatisfiesMecke N P (intensity d α))
    (hdim : 1 ≤ d) (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1)
    (ht : 0 < t) (hb : 0 ≤ β) (hb1 : β ≤ 1) :
    ∀ᵐ ω ∂P, ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
      Tendsto (fun k => spatialMean α β (r k) t (N ω)) atTop (𝓝 1) := by
  filter_upwards [(spatialMean_law_of_large_numbers hn hdim ha ha2 hd ht hb hb1).1] with ω h
  exact fun r hr => h.comp hr

-- Parameters d=2, α=3/2, q=4/3. The same C covers radius-dependent coupling functions
-- and the entire family of Mecke realizations.
theorem moving_coupling :
    ∃ C ≥ (0:ℝ), ∀ {Ξ : Type u} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
      {M : Kernel Ξ (Atom (Fin 2 → ℝ))} [IsSFiniteKernel M],
      SatisfiesMecke M Q (intensity 2 (3/2)) →
      ∀ B : ℝ → ℝ, (∀ r, B r ∈ Icc 0 1) → ∀ R ≥ Real.exp 1,
        (∫ ξ, |spatialMean (3/2) (B R) R 1 (M ξ) - 1| ∂Q) ≤
          C * R^(-(1/2:ℝ)) * (Real.log R)^(1/4:ℝ) := by
  obtain ⟨C,hC,H⟩ := spatialMean_L1_rate.{u} (d:=2) (α:=3/2) (q:=4/3) (t:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Ξ _ Q _ M _ hm B hB R hR
  convert H hm (hB R).1 (hB R).2 R hR using 1; norm_num

-- For positive real radii the normalization gives exactly unit first moment.
theorem expectation_exactly_one (hn : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hb : 0 ≤ β)
    (ht : 0 ≤ t) {R : ℝ} (hR : 0 < R) :
    (∫ ω, spatialMean α β R t (N ω) ∂P) = 1 := by
  have hi := spatial_field_integrable hn ha ha2 hd hb ht R
  have hpt (x : Fin d → ℝ) : (∫ ω, uStar α β (N ω) (t,x) ∂P) = 1 := by
    have hm : Measurable (fun ω => uStar α β (N ω) (t,x)) :=
      (measurable_uStar α β).comp (measurable_const.prodMk N.measurable)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => uStar_nonneg _ _ _ _))
      hm.aestronglyMeasurable, lintegral_uStar_eq hn ha ha2 hd hb t x ht]
    simp
  simp only [spatialMean,integral_const_mul]
  rw [← integral_integral_swap hi]
  simp_rw [hpt]
  rw [integral_const,smul_eq_mul, mul_one]
  have hmass : (boxMeasure d R).real univ = (2*R)^d := by
    simp only [Measure.real,boxMeasure,Measure.restrict_apply_univ,Real.volume_Icc_pi,
      show R- -R = 2*R by ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← ENNReal.ofReal_pow (show 0 ≤ 2*R by positivity),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*R)^d)]
  rw [hmass,inv_mul_cancel₀ (by positivity)]

#print axioms all_sample_chosen_sequences
#print axioms moving_coupling
#print axioms expectation_exactly_one
end Cor14Audit
