import StablePAM.Moments.BoundedCouplingLimits

/-! The lower probability and the one-eighth product threshold of Lemma 5.8. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The half-mean lower bound for a nonnegative variable with a relative Lᵖ bound.
The zero-mean case is included. -/
theorem probability_ge_half_mean {p K m : ℝ} (hp : 1 < p) (hK : 1 ≤ K) {X : Ω → ℝ}
    (hm : Measurable X) (h0 : 0 ≤ᵐ[P] X) (hX : MemLp X (ENNReal.ofReal p) P)
    (hmean : ∫ ω, X ω ∂P = m) (hrel : lpNorm X (ENNReal.ofReal p) P ≤ K*m) :
    (2*K)^(-p/(p-1)) ≤ P.real {ω | m/2 ≤ X ω} := by
  let A := {ω | m/2 ≤ X ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have hp0 := zero_lt_one.trans hp
  have hK0 := zero_lt_one.trans_le hK
  have hmean0 : 0 ≤ m := hmean ▸ integral_nonneg_of_ae h0
  rcases hmean0.eq_or_lt with hmz|hmp
  · have hfull : P A = 1 := by
      apply (prob_compl_eq_zero_iff hA).mp
      apply mem_ae_iff.mp
      change ∀ᵐ ω ∂P,m/2 ≤ X ω
      simpa [← hmz] using (show ∀ᵐ ω ∂P, 0 ≤ X ω from h0)
    change _ ≤ P.real A
    rw [Measure.real,hfull,ENNReal.toReal_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hp.le))
  let q := p/(p-1)
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp,?_⟩
    dsimp [q]; field_simp; ring
  let Y := A.indicator fun _ => (1:ℝ)
  have hY0 (ω) : 0 ≤ Y ω := indicator_nonneg (fun _ _ => zero_le_one) _
  have hY : MemLp Y (ENNReal.ofReal q) P :=
    (memLp_const (1:ℝ)).indicator hA.nullMeasurableSet
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq h0 (ae_of_all _ hY0) hX hY
  have hleft : (∫ ω, X ω * Y ω ∂P) = ∫ ω in A,X ω ∂P := by
    rw [← integral_indicator hA]; apply integral_congr_ae; apply ae_of_all
    intro ω; by_cases h : ω ∈ A <;> simp [Y,h]
  have hright : (∫ ω, Y ω ^ q ∂P) = P.real A := by
    rw [← integral_indicator_one hA]
    apply integral_congr_ae; apply ae_of_all; intro ω
    by_cases h : ω ∈ A <;> simp [Y,h,Real.zero_rpow hq.ne']
  have hnorm : (∫ ω, X ω ^ p ∂P)^(1/p) = lpNorm X (ENNReal.ofReal p) P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hX.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,one_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [h0] with ω hω using by rw [Real.norm_of_nonneg hω]
  rw [hleft,hright,hnorm] at hh
  have hi := hX.integrable (by simpa using hp.le : 1 ≤ ENNReal.ofReal p)
  have hlow : (∫ ω in Aᶜ,X ω ∂P) ≤ m/2 := by
    calc
      _ ≤ ∫ _ in Aᶜ, m/2 ∂P := setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hA.compl
        (fun ω hx => le_of_not_ge hx)
      _ ≤ _ := by rw [setIntegral_const,smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) (by simpa using (measureReal_mono (μ := P) (subset_univ Aᶜ)))
  have hsplit := integral_add_compl hA hi
  rw [hmean] at hsplit
  have hmul := mul_le_mul_of_nonneg_right hrel (Real.rpow_nonneg (show 0 ≤ P.real A from measureReal_nonneg) (1/q))
  have hmulp : m ≤ 2*(K*m*(P.real A)^(1/q)) := by linarith only [hh.trans hmul,hlow,hsplit]
  have hhalf : (2*K)⁻¹ ≤ (P.real A)^(1/q) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    apply le_of_mul_le_mul_left (a := m) (by nlinarith only [hmulp]) hmp
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hhalf hq.le
  rw [← Real.rpow_mul (measureReal_nonneg),one_div_mul_cancel hq.ne',Real.rpow_one,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at hpow
  simpa only [q,neg_div] using hpow

/-- Three mutually independent factors, with a possibly zero target and a nonnegative
deterministic attenuation. The probability constant is uniform in their means. -/
theorem probability_three_factor_lower_bound {p K b c : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hb : 0 ≤ b) (hbc : b ≤ c) (X : Fin 3 → Ω → ℝ) (m : Fin 3 → ℝ)
    (hI : iIndepFun X P) (hm : ∀ i, Measurable (X i)) (h0 : ∀ i, 0 ≤ᵐ[P] X i)
    (hX : ∀ i, MemLp (X i) (ENNReal.ofReal p) P) (hmean : ∀ i, (∫ ω, X i ω ∂P) = m i)
    (hrel : ∀ i, lpNorm (X i) (ENNReal.ofReal p) P ≤ K*m i) :
    (2*K)^(-3*p/(p-1)) ≤ P.real {ω | b*(∏ i,m i)/8 ≤ c*∏ i,X i ω} := by
  classical
  let A := fun i => {ω | m i / 2 ≤ X i ω}
  have pa (i) : (2*K)^(-p/(p-1)) ≤ P.real (A i) :=
    probability_ge_half_mean hp hK (hm i) (h0 i) (hX i) (hmean i) (hrel i)
  have hmi (i) : 0 ≤ m i := hmean i ▸ integral_nonneg_of_ae (h0 i)
  have hprod := hI.meas_iInter (s := A) (fun i => ⟨Ici (m i/2),measurableSet_Ici,rfl⟩)
  have hpR : P.real (⋂ i, A i) = ∏ i,P.real (A i) := by
    simp only [Measure.real,hprod,ENNReal.toReal_prod]
  have hsub : (⋂ i, A i) ⊆ {ω | b*(∏ i,m i)/8 ≤ c*∏ i,X i ω} := by
    intro ω hω
    have hi (i) : m i/2 ≤ X i ω := mem_iInter.mp hω i
    have he : (∏ i,m i / 2) = (∏ i,m i)/8 := by norm_num [Finset.prod_div_distrib]
    have hp' := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (div_nonneg (hmi i) (by norm_num : (0:ℝ)≤2))) (fun i _ => hi i)
    change b*(∏ i,m i)/8 ≤ c*∏ i,X i ω
    rw [mul_div_assoc,← he]
    exact mul_le_mul hbc hp' (Finset.prod_nonneg fun i _ => div_nonneg (hmi i) (by norm_num)) (hb.trans hbc)
  apply le_trans _ (measureReal_mono hsub)
  rw [hpR]
  calc
    (2*K)^(-3*p/(p-1)) = ∏ _ : Fin 3, (2*K)^(-p/(p-1)) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*K)]
      congr 1; ring
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _) (fun i _ => pa i)

end StablePAM
