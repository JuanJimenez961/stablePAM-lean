import StablePAM.Moments.SmallMarkBounds
import StablePAM.Moments.HeatChaosConvolution

/-! Iterated compensated point-source stochastic integrals for small marks. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM
private abbrev Pnt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev Atm (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ}

/-- The individual compensated Poisson chaos, with a point source at (s,y).
The heat links enforce strict time order. -/
noncomputable def smallKernelChaos (α β a b s : ℝ) (y : Fin d → ℝ) :
    ℕ → Pnt d → Measure (Atm d) → ℝ
  | 0, q, _ => (heat (q.1-s) q.2 y).toReal
  | n+1, q, m => compInt (fieldLink (weight β a b) s q (smallKernelChaos α β a b s y n)) (intensity d α) m

theorem measurable_smallKernelChaos {U : Type*} [MeasurableSpace U] (K : Kernel U (Atm d))
    [IsSFiniteKernel K] (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) :
    Measurable (fun z : Pnt d × U => smallKernelChaos α β a b s y n z.1 (K z.2)) := by
  induction n with
  | zero => exact (measurable_heat_comp (by fun_prop) (by fun_prop) measurable_const).ennreal_toReal
  | succ n ih =>
    let J := fun (w : (Pnt d × U) × Atm d) => fieldLink (weight β a b) s w.1.1 (smallKernelChaos α β a b s y n) w.2 (K w.1.2)
    have hm : Measurable J :=
      (((measurable_link heat (weight β a b) s measurable_heat (measurable_weight ..)).comp
          (show Measurable (fun w : (Pnt d × U) × Atm d => (w.1.1,w.2)) from
            (measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_toReal).mul
        (ih.comp (show Measurable (fun w : (Pnt d × U) × Atm d => ((w.2.1,w.2.2.1),w.1.2)) by fun_prop))
    have h1 := hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)
    have h2 := hm.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const (Pnt d × U) (intensity d α))
    exact h1.measurable.sub h2.measurable

/-- The actual iterated integral only sees atoms strictly before its endpoint. -/
theorem smallKernelChaos_add_dirac (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pnt d) (v : Atm d) (m : Measure (Atm d)) (hv : q.1 ≤ v.1) :
    smallKernelChaos α β a b s y n q (m+Measure.dirac v) = smallKernelChaos α β a b s y n q m := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    let G := fieldLink (weight β a b) s q (smallKernelChaos α β a b s y n)
    let D : Set (Atm d) := {p | p.1<q.1}
    have hD : MeasurableSet D := measurableSet_lt measurable_fst measurable_const
    have zeroG (p : Atm d) (h : p∉D) (m₀ : Measure (Atm d)) : G p m₀=0 := by
      simp [G,fieldLink,link,show ¬ (s<p.1 ∧ p.1<q.1) from fun hh => h hh.2]
    have eG : (fun p => G p (m+Measure.dirac v)) = fun p => G p m := by
      funext p; by_cases h : p∈D
      · exact congrArg (_*·) (ih (p.1,p.2.1) (le_trans (le_of_lt h) hv))
      · rw [zeroG p h,zeroG p h]
    change (∫ p, G p (m+Measure.dirac v) ∂(m+Measure.dirac v)) -
        (∫ p, G p (m+Measure.dirac v) ∂intensity d α) = _
    rw [eG]
    change _ = (∫ p, G p m ∂m) - _
    have hfun := fun (p : Atm d) (h : p∉D) => zeroG p h m
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hfun (μ := m+Measure.dirac v),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hfun (μ := m),
      Measure.restrict_add,restrict_dirac' hD,ite_eq_right (show v∉D from not_lt.mpr hv),add_zero]

/-- A jointly measurable version on the entire measurable space of configurations. -/
noncomputable def smallKernelChaosVersion (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pnt d) (m : Measure (Atm d)) : ℝ :=
  smallKernelChaos α β a b s y n q (finitize (intensity d α) m)

lemma measurable_smallKernelChaosVersion (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) :
    Measurable (uncurry (smallKernelChaosVersion α β a b s y n)) :=
  measurable_smallKernelChaos (finitize (intensity d α)) α β a b s y n

lemma smallKernelChaosVersion_add_dirac (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pnt d) (v : Atm d) (m : Measure (Atm d)) (hv : q.1≤v.1) :
    smallKernelChaosVersion α β a b s y n q (m+Measure.dirac v) = smallKernelChaosVersion α β a b s y n q m := by
  obtain ⟨D,hD,he⟩ := finitize_add_dirac (intensity d α) m v
  unfold smallKernelChaosVersion; rw [he]
  rcases hD with rfl | rfl
  · rw [add_zero]
  · exact smallKernelChaos_add_dirac _ _ _ _ _ _ _ _ _ _ hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atm d)} [IsSFiniteKernel N] {α β a b s p T : ℝ}

private noncomputable def J (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :=
  fieldLink (weight β a b) s q (smallKernelChaosVersion α β a b s y n)

private lemma measJ (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    Measurable (uncurry (J α β a b s y n q)) :=
  measurable_fieldLink (measurable_weight ..) s q (measurable_smallKernelChaosVersion ..)

private lemma predJ (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    IsPredictableFun (J α β a b s y n q) :=
  isPredictableFun_fieldLink _ _ _ (smallKernelChaosVersion_add_dirac α β a b s y n)

omit [IsSFiniteKernel N] in
private lemma ae_chaos_succ (hN : SatisfiesMecke N P (intensity d α))
    (β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    ∀ᵐ ω ∂P, smallKernelChaos α β a b s y (n+1) q (N ω) =
      compInt (J α β a b s y n q) (intensity d α) (N ω) := by
  filter_upwards [ae_finitize_eq hN] with ω h
  unfold smallKernelChaos compInt J fieldLink smallKernelChaosVersion
  rw [h]

omit [IsSFiniteKernel N] in
private lemma chaos_energy_le (hN : SatisfiesMecke N P (intensity d α)) (β a b s : ℝ)
    (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) {r : ℝ} (hr : 0<r) (B : Pnt d → ℝ≥0∞)
    (hB : ∀ t∈Ioo s q.1, ∀ x, (∫⁻ ω, ‖smallKernelChaos α β a b s y n (t,x) (N ω)‖ₑ^r ∂P) ≤ B (t,x)) :
    (∫⁻ ω, ∫⁻ z, ‖J α β a b s y n q z (N ω)‖ₑ^r ∂intensity d α ∂P) ≤
      (∫⁻ z, weight β a b z ^r ∂levyMeasure α) *
        ∫⁻ t in Ioo s q.1, ∫⁻ x, heat (q.1-t) q.2 x ^ r * B (t,x) := by
  apply (lintegral_fieldLink_le (N := N) (P := P) (measurable_weight ..) s q (measurable_smallKernelChaosVersion ..) hr).trans
  apply mul_le_mul' le_rfl
  apply setLIntegral_mono' measurableSet_Ioo; intro t ht
  apply lintegral_mono; intro x
  apply mul_le_mul' le_rfl
  apply le_trans _ (hB t ht x)
  apply lintegral_mono_ae; filter_upwards [ae_finitize_eq hN] with ω hh
  simp only [smallKernelChaosVersion,hh,le_refl]

omit [IsSFiniteKernel N] in
private lemma chaos_first_energy (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (hβ : 0≤β)
    (hl : 0<a) (hab : a≤b) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) {K : ℝ≥0∞} (hf : K≠⊤)
    (hK : ∀ t∈Ioo s q.1, ∀ x, (∫⁻ ω, ‖smallKernelChaos α β a b s y n (t,x) (N ω)‖ₑ ∂P) ≤ K * heat (t-s) x y) :
    (∫⁻ ω, ∫⁻ z, ‖J α β a b s y n q z (N ω)‖ₑ ∂intensity d α ∂P) ≤
      ENNReal.ofReal (mass α β a b)*ENNReal.ofReal (q.1-s)*K*heat (q.1-s) q.2 y := by
  have h := chaos_energy_le hN β a b s y n q zero_lt_one
    (fun u => K*heat (u.1-s) u.2 y) (by simpa using hK)
  simp only [ENNReal.rpow_one,lintegral_weight ha hβ hl hab] at h
  apply h.trans
  have e : (∫⁻ r in Ioo s q.1, ∫⁻ x, heat (q.1-r) q.2 x * (K*heat (r-s) x y)) =
      ∫⁻ _r in Ioo s q.1, K*heat (q.1-s) q.2 y := by
    apply setLIntegral_congr_fun measurableSet_Ioo; intro r hr
    simp_rw [mul_left_comm _ K]
    rw [lintegral_const_mul' _ _ hf]
    exact congrArg (K*·) ((isHarmonic_heat s y).lintegral_eq r q.1 q.2 hr.1 hr.2)
  rw [e,setLIntegral_const,Real.volume_Ioo]; exact le_of_eq (by ac_rfl)

private noncomputable def chaosL1Scale (α β a b T : ℝ) : ℝ≥0∞ :=
  2*ENNReal.ofReal (mass α β a b)*ENNReal.ofReal T

private lemma chaosL1Scale_finite (α β a b T : ℝ) : chaosL1Scale α β a b T ≠ ⊤ := by
  unfold chaosL1Scale; finiteness

/-- A first-moment estimate guaranteeing that each compensated iteration integrates
both the random measure and its compensator absolutely. -/
theorem smallKernelChaos_lintegral_enorm_le (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hT : q.1-s≤T) :
    (∫⁻ ω, ‖smallKernelChaos α β a b s y n q (N ω)‖ₑ ∂P) ≤
      (2*ENNReal.ofReal (mass α β a b)*ENNReal.ofReal T)^n * heat (q.1-s) q.2 y := by
  let C := chaosL1Scale α β a b T
  change _ ≤ C^n * _
  induction n generalizing q with
  | zero => simp [smallKernelChaos,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal_le]
  | succ n ih =>
    rw [lintegral_congr_ae ((ae_chaos_succ hN β a b s y n q).mono fun ω h => congrArg (‖·‖ₑ) h)]
    apply (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ) (measJ α β a b s y n q) (by simp) (predJ α β a b s y n q)).trans
    have h := chaos_first_energy hN ha hβ hl hab y n q (ENNReal.pow_ne_top (chaosL1Scale_finite α β a b T)) (by
      intro r hr x; exact ih (r,x) (by change r-s≤T; linarith [hr.2]))
    apply (mul_le_mul' (le_refl 2) h).trans
    calc _ ≤ 2*(ENNReal.ofReal (mass α β a b)*ENNReal.ofReal T*C^n*heat (q.1-s) q.2 y) := by
            gcongr
         _ = _ := by simp only [pow_succ,C,chaosL1Scale]; ac_rfl

private theorem chaos_first_energy_finite (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    (∫⁻ ω, ∫⁻ z, ‖J α β a b s y n q z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ⊤ := by
  let C := chaosL1Scale α β a b (q.1-s)
  have hC : C^n≠⊤ := ENNReal.pow_ne_top (chaosL1Scale_finite α β a b (q.1-s))
  apply ne_top_of_le_ne_top _ (chaos_first_energy hN ha hβ hl hab y n q hC (by
    intro t ht x; exact smallKernelChaos_lintegral_enorm_le hN ha hβ hl hab y n (t,x) (sub_le_sub_right ht.2.le s)))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hC) ENNReal.ofReal_ne_top

omit [IsSFiniteKernel N] in
theorem ae_smallKernelChaos_succ (hN : SatisfiesMecke N P (intensity d α))
    (β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    ∀ᵐ ω ∂P, smallKernelChaos α β a b s y (n+1) q (N ω) =
      compInt (fieldLink (weight β a b) s q (smallKernelChaosVersion α β a b s y n)) (intensity d α) (N ω) :=
  ae_chaos_succ hN β a b s y n q

theorem lintegral_smallKernelChaos_fieldLink_ne_top (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β a b) s q (smallKernelChaosVersion α β a b s y n) z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ⊤ :=
  chaos_first_energy_finite hN ha hβ hl hab y n q

/-- Almost-sure two-sided absolute integrability of the jointly measurable version. -/
theorem ae_integrable_smallKernelChaos_fieldLink (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    ∀ᵐ ω ∂P, Integrable (fun z => fieldLink (weight β a b) s q (smallKernelChaosVersion α β a b s y n) z (N ω)) (N ω) ∧
      Integrable (fun z => fieldLink (weight β a b) s q (smallKernelChaosVersion α β a b s y n) z (N ω)) (intensity d α) :=
  ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) (measJ α β a b s y n q)
    (by simp) (predJ α β a b s y n q) (chaos_first_energy_finite hN ha hβ hl hab y n q)

/-- At each iteration both terms of the compensated integral are genuine
absolutely integrable integrals almost surely. -/
theorem ae_integrable_smallKernelChaos_step (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) :
    ∀ᵐ ω ∂P, Integrable (fun z => fieldLink (weight β a b) s q (smallKernelChaos α β a b s y n) z (N ω)) (N ω) ∧
      Integrable (fun z => fieldLink (weight β a b) s q (smallKernelChaos α β a b s y n) z (N ω)) (intensity d α) := by
  have h := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) (measJ α β a b s y n q)
    (by simp) (predJ α β a b s y n q) (chaos_first_energy_finite hN ha hβ hl hab y n q)
  filter_upwards [h,ae_finitize_eq hN] with ω hω heq
  simpa only [J,fieldLink,smallKernelChaosVersion,heq] using hω

private theorem smallKernelChaos_p_step (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (hb : b≤1) (hp : α<p) (hp2 : p<2)
    (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (B : Pnt d → ℝ≥0∞)
    (hB : ∀ t∈Ioo s q.1, ∀ x, (∫⁻ ω, ‖smallKernelChaos α β a b s y n (t,x) (N ω)‖ₑ^p ∂P) ≤ B (t,x)) :
    (∫⁻ ω, ‖smallKernelChaos α β a b s y (n+1) q (N ω)‖ₑ^p ∂P) ≤
      ENNReal.ofReal (poissonMomentCost p)*ENNReal.ofReal (α/(p-α)*β^p)*
        ∫⁻ t in Ioo s q.1, ∫⁻ x, heat (q.1-t) q.2 x ^ p * B (t,x) := by
  rw [lintegral_congr_ae ((ae_chaos_succ hN β a b s y n q).mono fun ω h => congrArg (fun v : ℝ => ‖v‖ₑ^p) h)]
  apply (lintegral_compInt_rpow_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ) MeasurableSet.univ
    (measJ α β a b s y n q) (by simp) (predJ α β a b s y n q)
    (chaos_first_energy_finite hN ha hβ hl hab y n q) (ha.trans hp) hp2).trans
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  apply (chaos_energy_le hN β a b s y n q (zero_lt_one.trans (ha.trans hp)) B hB).trans
  apply mul_le_mul' _ le_rfl
  apply (lintegral_weight_rpow_le (zero_lt_one.trans ha).le hβ hl.le hp).trans
  apply ENNReal.ofReal_le_ofReal
  have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_one (hl.le.trans hab) hb (sub_pos.mpr hp).le)
    (mul_nonneg (zero_lt_one.trans ha).le (Real.rpow_nonneg hβ p))
  calc _ ≤ α*β^p/(p-α) := div_le_div_of_nonneg_right (by simpa using ht) (sub_pos.mpr hp).le
       _ = _ := by ring


/-- The deterministic envelope turns one compensated heat convolution into
the next chaos coefficient, including the mark and Poisson constants. -/
theorem smallKernelChaos_envelope_convolution (ha : 1<α) (hβ : 0≤β) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : s<q.1) :
    ENNReal.ofReal (poissonMomentCost p)*ENNReal.ofReal (α/(p-α)*β^p)*
      (∫⁻ t in Ioo s q.1, ∫⁻ x, heat (q.1-t) q.2 x^p *
        (ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
         ENNReal.ofReal ((t-s)^((n:ℝ)*heatChaosGamma d p)) * heat (t-s) x y^p)) =
    ENNReal.ofReal (smallKernelChaosPowerConstant d α β p (n+1)) *
      ENNReal.ofReal ((q.1-s)^(((n+1:ℕ):ℝ)*heatChaosGamma d p)) * heat (q.1-s) q.2 y^p := by
  have hg : 0<heatChaosGamma d p := sub_pos.mpr hd
  have hp0 := zero_lt_one.trans (ha.trans hp)
  let C := smallKernelChaosPowerConstant d α β p n
  let γ := heatChaosGamma d p
  let D := fun t : ℝ => ENNReal.ofReal ((t-s)^((n:ℝ)*γ))
  let B := fun u : Pnt d => ENNReal.ofReal C * D u.1 * heat (u.1-s) u.2 y^p
  have hC := smallKernelChaosPowerConstant_nonneg ha hp hp2 hβ hg n
  have inner (t : ℝ) : (∫⁻ x, heat (q.1-t) q.2 x ^p * B (t,x)) =
      ENNReal.ofReal C * ∫⁻ x, heat (q.1-t) q.2 x ^p * heat (t-s) x y ^p * D t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr; intro x; dsimp only [B]; ac_rfl
  change _ * (∫⁻ t in Ioo s q.1, ∫⁻ x, heat (q.1-t) q.2 x^p * B (t,x)) = _
  simp_rw [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (∫⁻ t in Ioo s q.1, ∫⁻ x, heat (q.1-t) q.2 x^p * heat (t-s) x y^p * D t) = _ from
      heat_pow_bridge_time_convolution hp0 hg hq n q.2 y]
  have hc : 0 ≤ poissonMomentCost p := by
    unfold poissonMomentCost; positivity [sub_pos.mpr hp2, sub_pos.mpr (ha.trans hp)]
  have hz : 0 ≤ α/(p-α)*β^p := by positivity [sub_pos.mpr hp,zero_lt_one.trans ha]
  have hdt := Real.rpow_nonneg (sub_nonneg.mpr hq.le) (((n:ℝ)+1)*heatChaosGamma d p)
  have hH := (heatChaosHp_pos (d := d) hp0).le
  have hcz : 0≤poissonMomentCost p*(α/(p-α)*β^p) := mul_nonneg hc hz
  rw [smallKernelChaosPowerConstant_succ hg n,Nat.cast_succ]
  simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hcz hC) hH),ENNReal.ofReal_mul (mul_nonneg hcz hC),
    ENNReal.ofReal_mul hcz,ENNReal.ofReal_mul hc,ENNReal.ofReal_mul (mul_nonneg hH hdt),ENNReal.ofReal_mul hH,C]
  ac_rfl

/-- The p-moment estimate for every individual chaos, with the exact ordered-time
beta integral, the Gaussian normalization, and the Poisson moment constant. -/
theorem smallKernelChaos_p_moment (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (hb : b≤1) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : s<q.1) :
    (∫⁻ ω, ‖smallKernelChaos α β a b s y n q (N ω)‖ₑ^p ∂P) ≤
      ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
      ENNReal.ofReal ((q.1-s)^((n:ℝ)*heatChaosGamma d p)) * heat (q.1-s) q.2 y ^ p := by
  have hg : 0<heatChaosGamma d p := sub_pos.mpr hd
  have hp0 := zero_lt_one.trans (ha.trans hp)
  induction n generalizing q with
  | zero =>
    simp [smallKernelChaos,smallKernelChaosPowerConstant_zero hg,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (show heat (q.1-s) q.2 y≠⊤ from ENNReal.ofReal_ne_top)]
  | succ n ih =>
    apply le_trans _ (smallKernelChaos_envelope_convolution ha hβ hp hp2 hd y n q hq).le
    exact smallKernelChaos_p_step hN ha hβ hl hab hb hp hp2 y n q
      (fun u => ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
        ENNReal.ofReal ((u.1-s)^((n:ℝ)*heatChaosGamma d p)) * heat (u.1-s) u.2 y^p)
      (fun t ht x => ih (t,x) ht.1)

/-- The manuscript's coefficient cₙ(T) in (2.17). -/
noncomputable def smallKernelChaosConstant (d : ℕ) (α p T : ℝ) (n : ℕ) : ℝ :=
  ((poissonMomentCost p * heatChaosHp d p * α/(p-α))^n *
    Real.Gamma (heatChaosGamma d p)^(n+1) * T^((n:ℝ)*heatChaosGamma d p) /
    Real.Gamma (((n:ℝ)+1)*heatChaosGamma d p))^(1/p)

private lemma chaosConstant_eq (d : ℕ) (α p T : ℝ) (n : ℕ) :
    smallKernelChaosConstant d α p T n =
      (smallKernelChaosPowerConstant d α 1 p n * T^((n:ℝ)*heatChaosGamma d p))^(1/p) := by
  unfold smallKernelChaosConstant smallKernelChaosPowerConstant
  simp only [Real.one_rpow,mul_one]
  rw [show poissonMomentCost p * heatChaosHp d p * α / (p-α) =
    poissonMomentCost p * (α/(p-α)) * heatChaosHp d p by ring]
  congr 1; ring

/-- The p-th root of the deterministic moment envelope, uniformly up to T. -/
theorem smallKernelChaos_envelope_root (ha : 1<α) (hβ : 0≤β) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : s<q.1) (hT : q.1-s≤T) :
    (ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
      ENNReal.ofReal ((q.1-s)^((n:ℝ)*heatChaosGamma d p)) * heat (q.1-s) q.2 y ^ p) ^ (1/p) ≤
    ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-s) q.2 y := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hg : 0<heatChaosGamma d p := sub_pos.mpr hd
  have hw := Real.rpow_le_rpow (sub_nonneg.mpr hq.le) hT (mul_nonneg (Nat.cast_nonneg n) hg.le)
  have hC := smallKernelChaosPowerConstant_nonneg ha hp hp2 (β := (1:ℝ)) zero_le_one hg n
  have hT0 := (sub_pos.mpr hq).le.trans hT
  calc
    _ ≤ (ENNReal.ofReal (smallKernelChaosPowerConstant d α β p n) *
        ENNReal.ofReal (T^((n:ℝ)*heatChaosGamma d p)) * heat (q.1-s) q.2 y ^ p) ^ (1/p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw)) le_rfl
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),← ENNReal.rpow_mul,mul_one_div_cancel hp0.ne',
        ENNReal.rpow_one,smallKernelChaosPowerConstant_beta hβ n,chaosConstant_eq]
      congr 1
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hβ _) hC), ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ _) hC) (Real.rpow_nonneg hT0 _)) (by positivity)]
      congr 1
      rw [mul_assoc,Real.mul_rpow (Real.rpow_nonneg hβ _) (mul_nonneg hC (Real.rpow_nonneg hT0 _)),
        ← Real.rpow_mul hβ,show (n:ℝ)*p*(1/p)=n by field_simp,Real.rpow_natCast]

/-- Equation (2.17), simultaneously for every order and every positive band
(a,b] contained in (0,1]. -/
theorem smallKernelChaos_eLpNorm_le (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (hb : b≤1) (hp : α<p) (hp2 : p<2)
    (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (n : ℕ) (q : Pnt d) (hq : s<q.1) (hT : q.1-s≤T) :
    eLpNorm (fun ω => smallKernelChaos α β a b s y n q (N ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (β^n * smallKernelChaosConstant d α p T n) * heat (q.1-s) q.2 y := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hg : 0<heatChaosGamma d p := sub_pos.mpr hd
  have hP := smallKernelChaos_p_moment hN ha hβ hl hab hb hp hp2 hd y n q hq
  have hmeas : AEStronglyMeasurable (fun ω => smallKernelChaos α β a b s y n q (N ω)) P :=
    ((measurable_smallKernelChaos N α β a b s y n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hmeas,ENNReal.toReal_ofReal hp0.le]
  apply (ENNReal.rpow_le_rpow hP (by positivity : 0≤1/p)).trans
  exact smallKernelChaos_envelope_root ha hβ hp hp2 hd y n q hq hT

end StablePAM
