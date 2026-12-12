import StablePAM.Comparison.RetainedMecke
import StablePAM.Moments.KernelMoment

/-! Lower-tail probabilities for the two small-mark coefficients in Section 4. -/
open MeasureTheory ProbabilityTheory Set Real ENNReal
namespace StablePAM.SectionFour

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a p T : ℝ}

/-- One time-convolution bound for both the flat and the point initial profile. -/
noncomputable def timeCost (d : ℕ) (p T : ℝ) :=
  8 * Real.exp T * Real.Gamma (1 - (d:ℝ)*(p-1)/2)

lemma flat_cost (hp : 1 < p) (hd : (d:ℝ)*(p-1)/2 < 1)
    (q : ℝ × (Fin d → ℝ)) (ht : q.1 ≤ T) :
    (∫⁻ r in Ioo 0 q.1, ∫⁻ x, heat (q.1-r) q.2 x ^ p) ≤ ENNReal.ofReal (timeCost d p T) := by
  let v := (d:ℝ)*(p-1)/2
  have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hd)
  have hg := lintegral_Ioo_rpow_mul_exp_le (ϑ := v) hd (lam := 1) zero_lt_one q.1
  apply le_trans _ (hg.trans ?_)
  · apply setLIntegral_mono' measurableSet_Ioo
    intro r hr
    have htime := sub_pos.mpr hr.2
    have hk := heat_rpow_le (sub_nonneg.mpr hp.le) htime q.2
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal ((q.1-r)^(-v)) * heat (q.1-r) q.2 x := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← sub_add_cancel p 1, ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp.le) zero_le_one,
          ENNReal.rpow_one]
        exact mul_le_mul' (hk _) le_rfl
      _ = _ * 1 := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heat_lintegral_eq_one htime]
      _ ≤ _ := by
        apply mul_le_mul_right
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        linarith [Real.one_le_exp (show 0 ≤ 1*r by linarith [hr.1])]
  · simp only [one_mul,div_one,Real.one_rpow,one_mul] at *
    apply ENNReal.ofReal_le_ofReal
    dsimp [timeCost,v] at *
    gcongr; norm_num

private lemma bridge_cost (hp : 1 < p) (hd : (d:ℝ)*(p-1)/2 < 1)
    (l : ℝ) (w : Fin d → ℝ) (hl : 0 ≤ l) (q : ℝ × (Fin d → ℝ)) (ht : q.1 ≤ T) :
    (∫⁻ r in Ioo l q.1, ∫⁻ x, heat (q.1-r) q.2 x ^ p * heat (r-l) x w ^ p) ≤
      ENNReal.ofReal (timeCost d p T) * heat (q.1-l) q.2 w ^ p := by
  let v := (d:ℝ)*(p-1)/2
  let B := fun r : ℝ => ENNReal.ofReal (2 * exp (1*(r-l))) *
    ENNReal.ofReal (((q.1-r)*(r-l)/(q.1-l))^(-v))
  have hB : Measurable B := by unfold B; fun_prop
  have hv : 0 ≤ v := by unfold v; positivity
  have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hd)
  have hb := lintegral_Ioo_bridge hv hd (lam := 1) zero_lt_one l q.1
  calc
    _ ≤ ∫⁻ r in Ioo l q.1, B r * heat (q.1-l) q.2 w ^ p := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have h := lintegral_heat_rpow_mul_heat_rpow_le (sub_nonneg.mpr hp.le) (sub_pos.mpr hr.2)
        (sub_pos.mpr hr.1) q.2 w
      rw [show 1+(p-1) = p by ring,show q.1-r+(r-l) = q.1-l by ring] at h
      apply h.trans
      apply mul_le_mul_left
      unfold B
      apply le_mul_of_one_le_left' 
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith [Real.one_le_exp (show 0 ≤ 1*(r-l) by linarith [hr.1])]
    _ ≤ _ := by
      rw [lintegral_mul_const _ hB]
      apply mul_le_mul_left
      apply hb.trans
      apply ENNReal.ofReal_le_ofReal
      dsimp [timeCost,v] at *
      simp only [div_one,Real.one_rpow,one_mul]
      nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show q.1-l ≤ T by linarith)) hΓ.le]

/-- Finite-horizon Picard estimate with baseline coefficient one. This retains the
small factor from the p-th mark moment in the excess over the deterministic profile. -/
private lemma profile_moment (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1) (hp : α < p) (hp2 : p < 2)
    (l : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (hg : IsHarmonic heat volume l g)
    {C k : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hκ : (∫⁻ z, weight β a 1 z ^ p ∂levyMeasure α) ≤ ENNReal.ofReal k) (hsmall : k*C ≤ 1/2)
    (hcost : ∀ q : ℝ × (Fin d → ℝ), l ≤ q.1 → q.1 ≤ T →
      (∫⁻ r in Ioo l q.1, ∫⁻ x, heat (q.1-r) q.2 x ^ p * g (r,x)^p) ≤ ENNReal.ofReal C * g q^p)
    (q : ℝ × (Fin d → ℝ)) (hl : l ≤ q.1) (ht : q.1 ≤ T) :
    (∫⁻ ω, sol heat (weight β a 1) l g (mass α β a 1) (N ω) q ^ p ∂P) ≤
      ENNReal.ofReal (1+2*(k*C)) * g q^p := by
  let w := weight β a 1
  let κ := ∫⁻ z, w z ^ p ∂levyMeasure α
  let b := ENNReal.ofReal (1+2*(k*C))
  have hb : b ≤ 2 := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    apply ENNReal.ofReal_le_ofReal; linarith
  have hm := lintegral_sol_add_rpow_le heat w l g (meckeAfter_of_satisfiesMecke hN l)
    isTransitionDensity_heat (measurable_weight _ _ _) hg 0 (mass_nonneg hα hβ ha ha1)
    (lintegral_weight hα hβ ha ha1) (θ := p-1) (by linarith) (by linarith) 0 q hl
  simp only [zero_add,measure_univ,one_mul,show 1+(p-1) = p by ring] at hm
  apply hm.trans
  clear hm
  apply iSup_le
  intro j
  induction j generalizing q with
  | zero => exact zero_le
  | succ j ih =>
    rw [BK_succ,sol_zero,show 1+(p-1) = p by ring]
    simp only [solK_zero]
    have hi : (∫⁻ r in Ioo l q.1, ∫⁻ x, heat (q.1-r) q.2 x ^ p *
        BK heat w l g volume 0 (p-1) κ 0 j (r,x)) ≤ 2 * (ENNReal.ofReal C * g q^p) := by
      calc
        _ ≤ ∫⁻ r in Ioo l q.1, ∫⁻ x, 2 * (heat (q.1-r) q.2 x ^ p * g (r,x)^p) := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro r hr
          apply lintegral_mono
          intro x
          dsimp only
          rw [mul_left_comm (2:ℝ≥0∞)]
          exact mul_le_mul' le_rfl ((ih (r,x) hr.1.le (hr.2.le.trans ht)).trans (mul_le_mul' hb le_rfl))
        _ ≤ _ := by
          simp_rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
          exact mul_le_mul' le_rfl (hcost q hl ht)
    apply (add_le_add le_rfl (mul_le_mul' hκ hi)).trans_eq
    rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul hk]
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    ring

private lemma gap_pos (hp : 1 < p) : 0 < markPsi p (1/2) := by
  have h := one_add_mul_self_lt_rpow_one_add (s := -(1/2:ℝ)) (by norm_num) (by norm_num) hp
  norm_num [markPsi] at *
  linarith

private lemma psi_nonneg (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ markPsi p x := by
  have h := one_add_mul_self_le_rpow_one_add (s := x-1) (by linarith) hp.le
  rw [show 1+(x-1)=x by ring] at h
  unfold markPsi; linarith

private lemma psi_half (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    markPsi p (1/2) ≤ markPsi p x := by
  have ha : AntitoneOn (markPsi p) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · unfold markPsi; fun_prop
    · intro y hy
      have hy' : y ∈ Ioo 0 1 := by simpa using hy
      have hd := ((Real.hasDerivAt_rpow_const (x := y) (Or.inl hy'.1.ne') (p := p)).sub_const 1).sub
        (((hasDerivAt_id y).sub_const 1).const_mul p)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Ioo 0 1 := by simpa using hy
      have hd := ((Real.hasDerivAt_rpow_const (x := y) (Or.inl hy'.1.ne') (p := p)).sub_const 1).sub
        (((hasDerivAt_id y).sub_const 1).const_mul p)
      unfold markPsi
      change deriv _ y ≤ 0
      apply hd.deriv.trans_le
      nlinarith [mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hy'.1.le hy'.2.le (sub_nonneg.mpr hp.le)) (zero_lt_one.trans hp).le]
  exact ha ⟨hx,by linarith⟩ (by constructor <;> norm_num) hx'

/-- A normalized p-th moment within ε of one bounds the probability of losing half
the mean. Both random coefficients have exactly their prescribed first moments. -/
private lemma prob_below_half {U : Ω → ℝ≥0∞} (hU : Measurable U) {m : ℝ≥0∞}
    (hm₀ : m ≠ 0) (hm : m ≠ ∞) (hmean : ∫⁻ ω, U ω ∂P = m)
    (hp : 1 < p) {ε : ℝ} (hε : 0 ≤ ε)
    (hpow : ∫⁻ ω, U ω ^ p ∂P ≤ ENNReal.ofReal (1+ε) * m ^ p) :
    P.real {ω | U ω < m/2} ≤ ε / markPsi p (1/2) := by
  let X := fun ω => U ω / m
  have hX : Measurable X := hU.div_const _
  have hμ : ∫⁻ ω, X ω ∂P = 1 := by
    simp only [X,div_eq_mul_inv,lintegral_mul_const _ hU,hmean,ENNReal.mul_inv_cancel hm₀ hm]
  have hp0 := (zero_lt_one.trans hp).le
  have hXpow : (∫⁻ ω, X ω^p ∂P) ≤ ENNReal.ofReal (1+ε) := by
    unfold X
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp0]
    rw [show (fun ω => U ω ^ p / m ^ p) = (fun ω => U ω ^ p * (m^p)⁻¹) from rfl,lintegral_mul_const _ (hU.pow_const p)]
    apply (mul_le_mul' hpow le_rfl).trans_eq
    rw [mul_assoc,ENNReal.mul_inv_cancel ((ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hm₀) hp0).ne')
      (ENNReal.rpow_ne_top_of_nonneg hp0 hm),mul_one]
  have hfin := ae_lt_top hX (hμ.trans_ne ENNReal.one_ne_top)
  have hi := integrable_toReal_of_lintegral_ne_top hX.aemeasurable (hμ.trans_ne ENNReal.one_ne_top)
  have hj := integrable_toReal_of_lintegral_ne_top (hX.pow_const p).aemeasurable
    (hXpow.trans_lt ENNReal.ofReal_lt_top).ne
  have hi' : ∫ ω, (X ω).toReal ∂P = 1 := by rw [integral_toReal hX.aemeasurable hfin,hμ,ENNReal.toReal_one]
  have hj' : (∫ ω, (X ω).toReal ^ p ∂P) ≤ 1+ε := by
    simp only [ENNReal.toReal_rpow]
    rw [integral_toReal (hX.pow_const p).aemeasurable (ae_lt_top (hX.pow_const p) (hXpow.trans_lt ENNReal.ofReal_lt_top).ne)]
    simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1+ε)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hXpow
  have hjr : Integrable (fun ω => (X ω).toReal ^ p) P := by simpa only [← ENNReal.toReal_rpow] using hj
  have hsi : Integrable (fun ω => markPsi p (X ω).toReal) P :=
    (hjr.sub (integrable_const 1)).sub ((hi.sub (integrable_const 1)).const_mul p)
  have hE : (∫ ω, markPsi p (X ω).toReal ∂P) ≤ ε := by
    unfold markPsi
    have h1 : Integrable (fun ω => (X ω).toReal ^ p - 1) P := hjr.sub (integrable_const 1)
    have h2 : Integrable (fun ω => p * ((X ω).toReal - 1)) P := (hi.sub (integrable_const 1)).const_mul p
    rw [integral_sub h1 h2,
      integral_sub hjr (integrable_const 1),integral_const_mul, integral_sub hi (integrable_const 1),hi']
    simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,sub_zero]
    linarith
  have hbound := (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => psi_nonneg hp (x := (X ω).toReal) ENNReal.toReal_nonneg)
    hsi (markPsi p (1/2))).trans hE
  apply (le_div_iff₀ (gap_pos hp)).mpr
  rw [mul_comm]
  apply le_trans _ hbound
  apply mul_le_mul_of_nonneg_left _ (gap_pos hp).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  apply psi_half hp ENNReal.toReal_nonneg
  have hxu : X ω ≤ 1/2 := by
    change U ω / m ≤ 1/2
    rw [ENNReal.div_le_iff hm₀ hm]
    exact (show U ω < m/2 from hω).le.trans_eq (by rw [div_eq_mul_inv,one_div,mul_comm])
  simpa using ENNReal.toReal_mono (by norm_num : (1/2:ℝ≥0∞) ≠ ∞) hxu

/-- The constant multiplying β^p in the two-coefficient failure probability. -/
noncomputable def coefficientCost (d : ℕ) (α p T : ℝ) :=
  (α/(p-α) * timeCost d p T) * (2 + 4 / markPsi p (1/2))

set_option maxHeartbeats 700000 in
/-- The small-mark flat field and point-to-point kernel pass the retained tests except
on an event of probability at most C(d,α,p,T) β^p, uniformly in the lower cutoff. -/
theorem retainedGood_failure (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (ha1 : a ≤ 1) (hp : α < p) (hp2 : p < 2)
    (hd : (d:ℝ)*(p-1)/2 < 1) (q : ℝ × (Fin d → ℝ)) (z : Atom (Fin d → ℝ))
    (hr : 0 ≤ z.1) (hrs : z.1 < q.1) (ht : q.1 ≤ T) :
    P.real {ω | ¬retainedGood α β a q z (N ω)} ≤ coefficientCost d α p T * β^p := by
  let C := timeCost d p T
  let k := α/(p-α) * β^p
  have hα0 := zero_lt_one.trans hα
  have hp1 := hα.trans hp
  have hden := sub_pos.mpr hp
  have hgap := gap_pos hp1
  have hC : 0 ≤ C := by unfold C timeCost; positivity [Real.Gamma_pos_of_pos (sub_pos.mpr hd)]
  have hk : 0 ≤ k := by unfold k; positivity
  have hcost : coefficientCost d α p T * β^p = 2*(k*C) + 4*(k*C)/markPsi p (1/2) := by
    unfold coefficientCost k C; ring
  rw [hcost]
  by_cases hsmall : k*C ≤ 1/2
  swap
  · have hprob : P.real {ω | ¬retainedGood α β a q z (N ω)} ≤ 1 := by
      simp
    exact hprob.trans ((by linarith only [hsmall] : 1 ≤ 2*(k*C)).trans (le_add_of_nonneg_right (by positivity)))
  have hκ : (∫⁻ v, weight β a 1 v ^ p ∂levyMeasure α) ≤ ENNReal.ofReal k := by
    apply (lintegral_weight_rpow_le (α := α) (b := 1) hα0.le hβ ha.le hp).trans_eq
    congr 1; simp [k]; ring
  let H := heat (q.1-z.1) q.2 z.2.1
  let U := fun ω => cutoffSol α β a 1 (N ω) (z.1,z.2.1)
  let Z := fun ω => cutoffKernel α β a 1 (N ω) z.1 z.2.1 q
  have hU : Measurable U := by
    unfold U
    have h := (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := 1)).comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => ((z.1,z.2.1),ω)))
    simpa only [Function.comp_def] using h
  have hZ : Measurable Z := by
    unfold Z
    have h := (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := 1) z.1 z.2.1).comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
    simpa only [Function.comp_def] using h
  have hf := profile_moment hN hα hβ ha ha1 hp hp2 0 (fun _ => 1) (isHarmonic_one 0)
    hC hk hκ hsmall (fun v _ hv => by simpa using flat_cost hp1 hd v hv) (z.1,z.2.1) hr (hrs.le.trans ht)
  have hu := prob_below_half (P := P) (U := U) (m := 1) hU one_ne_zero ENNReal.one_ne_top (lintegral_cutoffSol hN hα hβ ha ha1 hr _)
    hp1 (ε := 2*(k*C)) (by positivity) (by simpa [U,cutoffSol] using hf)
  have hker := profile_moment hN hα hβ ha ha1 hp hp2 z.1 (kprof heat z.1 z.2.1)
    (isHarmonic_heat z.1 z.2.1) hC hk hκ hsmall (fun v _ hv => bridge_cost hp1 hd _ _ hr v hv) q hrs.le ht
  have hH : H ≠ 0 := by
    unfold H; rw [heat_eq]; apply ENNReal.ofReal_ne_zero_iff.mpr
    have := sub_pos.mpr hrs
    positivity
  have hz := prob_below_half (P := P) (U := Z) (m := H) hZ hH (show H ≠ ∞ from ENNReal.ofReal_ne_top) (lintegral_cutoffKernel hN hα hβ ha ha1 hrs.le _ _)
    hp1 (ε := 2*(k*C)) (by positivity) hker
  have hsub : {ω | ¬retainedGood α β a q z (N ω)} ⊆ {ω | U ω < 1/2} ∪ {ω | Z ω < H/2} := by
    intro ω hω
    by_contra hn
    exact hω ⟨le_of_not_gt (fun h => hn (Or.inl h)),le_of_not_gt (fun h => hn (Or.inr h))⟩
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  change P.real {ω | U ω < 1/2} + P.real {ω | Z ω < H/2} ≤ _
  apply (add_le_add hu hz).trans
  rw [show 2*(k*C)/markPsi p (1/2) + 2*(k*C)/markPsi p (1/2) = 4*(k*C)/markPsi p (1/2) by ring]
  exact le_add_of_nonneg_left (by positivity)

end StablePAM.SectionFour
