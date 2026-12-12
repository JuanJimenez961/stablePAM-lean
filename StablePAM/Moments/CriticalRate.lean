import StablePAM.Moments.CriticalScaling

/-! The centered critical cutoff estimate of Proposition 2.6. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM.SectionFour
attribute [local irreducible] cutoffSol sol
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α p T : ℝ}

private noncomputable def smallCenteredNormCost (d : ℕ) (α p T : ℝ) : ℝ≥0∞ :=
  let k := α/(p-α)
  let r := momentRate d (p-1) k
  (ENNReal.ofReal (poissonMomentCost p) * ENNReal.ofReal k *
    (ENNReal.ofReal (heatMomentCost d p r) * ENNReal.ofReal (2*Real.exp (r*T))))^(1/p)

/-- A deterministic choice of the constant in Proposition 2.6. -/
noncomputable def criticalRateConstant (d : ℕ) (α p T : ℝ) : ℝ :=
  let A := α/(α-1)*T
  let M := 4*Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1*T)
  (smallCenteredNormCost d α p T + ENNReal.ofReal A +
    ENNReal.ofReal (Real.exp A) * (ENNReal.ofReal M)^(1/α)).toReal

private lemma small_field_centered_norm (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (T : ℝ) :
    let K := smallCenteredNormCost d α p T
    K ≠ ∞ ∧ ∀ {β a : ℝ}, 0 ≤ β → β ≤ 1 → 0 < a → a ≤ 1 →
      ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ T →
        eLpNorm (fun ω => (cutoffSol α β a 1 (N ω) q).toReal - 1) (ENNReal.ofReal α) P ≤
          K * ENNReal.ofReal β := by
  let k := α/(p-α)
  let r := momentRate d (p-1) k
  let A := ENNReal.ofReal (poissonMomentCost p) * ENNReal.ofReal k *
    (ENNReal.ofReal (heatMomentCost d p r) * ENNReal.ofReal (2*Real.exp (r*T)))
  have hp0 := zero_lt_one.trans (hα.trans hp)
  have hk : 0 ≤ k := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hp).le
  have hr : 0 ≤ r := (momentRate_pos hk hd).le
  have hA : A ≠ ∞ := by dsimp only [A]; finiteness
  refine ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hA,?_⟩
  intro β a hβ hβ1 ha ha1 q hq ht
  let F := fun ω => (cutoffSol α β a 1 (N ω) q).toReal - 1
  have hF : Measurable F := ((measurable_cutoffSol.comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))).ennreal_toReal).sub measurable_const
  have he := small_field_centered hN hα hβ hβ1 ha ha1 hp hp2 hd q hq
  have hI : (∫⁻ ω, ‖F ω‖ₑ^p ∂P) ≤ A * (ENNReal.ofReal β)^p := by
    apply he.trans
    change ENNReal.ofReal (poissonMomentCost p) * ENNReal.ofReal (k*β^p) *
      (ENNReal.ofReal (heatMomentCost d p r) * heatMomentEnvelope 0 r p (fun _ => 1) q) ≤ _
    rw [ENNReal.ofReal_mul hk]
    simp only [heatMomentEnvelope,sub_zero,ENNReal.one_rpow,mul_one]
    calc
      _ ≤ ENNReal.ofReal (poissonMomentCost p) * (ENNReal.ofReal k * ENNReal.ofReal (β^p)) *
          (ENNReal.ofReal (heatMomentCost d p r) * ENNReal.ofReal (2*Real.exp (r*T))) := by gcongr
      _ = _ := by
        dsimp only [A]
        rw [ENNReal.ofReal_rpow_of_nonneg hβ hp0.le]
        ac_rfl
  apply (eLpNorm_le_eLpNorm_of_exponent_le (f := F) (ENNReal.ofReal_le_ofReal hp.le)).trans
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  apply (ENNReal.rpow_le_rpow hI (by positivity : 0 ≤ 1/p)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p),← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne',ENNReal.rpow_one]
  rfl

/-- Proposition 2.6. A single finite constant works for all positive lower
cutoffs, upper cutoffs in the critical regime, couplings and endpoints up to T. -/
theorem critical_field_centered_explicit (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (T : ℝ) (hT : 0 ≤ T) :
    ∀ {β a b : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b →
      α*β^α*Real.log b ≤ 1 → ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ T →
      eLpNorm (fun ω => (cutoffSol α β a b (N ω) q).toReal-1) (ENNReal.ofReal α) P ≤
        ENNReal.ofReal (criticalRateConstant d α p T * (β + (α*β^α*Real.log b)^(1/α))) := by
  have hα0 := zero_lt_one.trans hα
  let A := α/(α-1)*T
  let E := Real.exp A
  let M := 4*Real.exp (rate218 d (p-1) (α-1) (α/(p-α)) 1*T)
  let H := (ENNReal.ofReal M)^(1/α)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg hα0.le (sub_nonneg.mpr hα.le)) hT
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hH : H ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  let K := smallCenteredNormCost d α p T
  obtain ⟨hK,hsmall⟩ := small_field_centered_norm hN hα hp hp2 hd T
  let C := K + ENNReal.ofReal A + ENNReal.ofReal E * H
  have hC : C ≠ ∞ := by dsimp only [C]; finiteness
  change ∀ {β a b : ℝ}, _ → _ → _ → _ → _ → _ → ∀ q : ℝ × (Fin d → ℝ), _ → _ → _ ≤ ENNReal.ofReal (C.toReal * _)
  intro β a b hβ hβ1 ha ha1 hb hm q hq ht
  let R := β + (α*β^α*Real.log b)^(1/α)
  have hR : β ≤ R := le_add_of_nonneg_right (Real.rpow_nonneg
    (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hβ.le _)) (Real.log_nonneg hb)) _)
  have hR0 := hβ.le.trans hR
  obtain ⟨Y,hY,hM,hbound⟩ := exists_critical_comparison_field hN hα hβ hβ1 ha ha1 hb hp hp2 hd hm q hq ht
  let D := Real.exp (-(mass α β 1 b*q.1))
  let s := fun ω => (cutoffSol α β a 1 (N ω) q).toReal
  let f := fun ω => (cutoffSol α β a b (N ω) q).toReal-1
  let y := fun ω => (Y ω).toReal
  have hU (v : ℝ) : Measurable (fun ω => cutoffSol α β a v (N ω) q) := measurable_cutoffSol.comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  have hf : Measurable f := (hU b).ennreal_toReal.sub measurable_const
  have hs : Measurable (fun ω => s ω-1) := (hU 1).ennreal_toReal.sub measurable_const
  have hYf := ae_lt_top (hY.pow_const α) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM)
  have hfin (v) (hv : a ≤ v) := ae_lt_top (hU v)
    ((lintegral_cutoffSol hN hα hβ.le ha hv hq q.2).trans_ne ENNReal.one_ne_top)
  have hδ : 1-D ≤ β*A := by
    have hfac : 0 ≤ α*β/(α-1) := div_nonneg (mul_nonneg hα0.le hβ.le) (sub_nonneg.mpr hα.le)
    have hcl : mass α β 1 b ≤ β*(α/(α-1)) := by
      unfold mass
      rw [Real.one_rpow]
      apply (mul_le_of_le_one_right hfac (sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hb) _))).trans_eq
      ring
    have hct := mul_le_mul hcl ht hq (mul_nonneg hβ.le (div_nonneg hα0.le (sub_nonneg.mpr hα.le)))
    dsimp only [D,A]
    linarith [Real.add_one_le_exp (-(mass α β 1 b*q.1))]
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hD1 : D ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mass_nonneg hα hβ.le zero_lt_one hb) hq))
  have hpoint : ∀ᵐ ω ∂P, ‖f ω‖ ≤ ‖s ω-1‖ + β*A + R*E*y ω := by
    filter_upwards [hfin 1 ha1,hfin b (ha1.trans hb),hYf] with ω hsfin huf hyα
    have hy : Y ω ≠ ∞ := by intro he; simp [he,ENNReal.top_rpow_of_pos hα0] at hyα
    obtain ⟨hl,hu⟩ := hbound ω
    have hflo := (ENNReal.toReal_mono huf.ne hl)
    have hfhi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsfin.ne,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy⟩) hu
    change (ENNReal.ofReal D * cutoffSol α β a 1 (N ω) q).toReal ≤ _ at hflo
    change _ ≤ (ENNReal.ofReal D * cutoffSol α β a 1 (N ω) q + ENNReal.ofReal (R*E)*Y ω).toReal at hfhi
    simp only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsfin.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hD,ENNReal.toReal_ofReal (mul_nonneg hR0 hE)] at hflo hfhi
    change D*s ω ≤ (cutoffSol α β a b (N ω) q).toReal at hflo
    change (cutoffSol α β a b (N ω) q).toReal ≤ D*s ω+R*E*y ω at hfhi
    have hnorm : |D*s ω-1| ≤ |s ω-1|+β*A := by
      calc
        _ = |D*(s ω-1)+(D-1)| := by congr 1; ring
        _ ≤ |D*(s ω-1)|+|D-1| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul,abs_of_nonneg hD,abs_of_nonpos (sub_nonpos.mpr hD1)]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hD1) (by linarith)
    have htail : 0 ≤ R*E*y ω := mul_nonneg (mul_nonneg hR0 hE) ENNReal.toReal_nonneg
    simp only [f,Real.norm_eq_abs]
    obtain ⟨hlo,hhi⟩ := abs_le.mp hnorm
    apply abs_le.mpr
    constructor <;> linarith
  let u := fun ω => ‖s ω-1‖
  let v := fun _ : Ω => β*A
  let t := (R*E) • y
  let r := ENNReal.ofReal α
  have hr : 1 ≤ r := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hα.le
  have hYnorm : eLpNorm y r P ≤ H := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
      hY.ennreal_toReal.aestronglyMeasurable,ENNReal.toReal_ofReal hα0.le]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow (by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le) hα0.le).trans hM
  have hu : eLpNorm u r P ≤ K*ENNReal.ofReal β := by
    dsimp only [u]
    rw [eLpNorm_norm _ hs.aestronglyMeasurable]
    exact hsmall hβ.le hβ1 ha ha1 q hq ht
  have hv : eLpNorm v r P = ENNReal.ofReal (β*A) := by
    simpa only [v,measure_univ,ENNReal.one_rpow,mul_one,Real.eNorm_eq_ofReal (mul_nonneg hβ.le hA)] using
      (eLpNorm_const' (μ := P) (β*A) (p := r) (by exact (ENNReal.ofReal_pos.mpr hα0).ne') ENNReal.ofReal_ne_top)
  have ht' : eLpNorm t r P ≤ ENNReal.ofReal (R*E)*H := by
    rw [show t = (R*E) • y from rfl,eLpNorm_const_smul,Real.eNorm_eq_ofReal (mul_nonneg hR0 hE)]
    exact mul_le_mul' le_rfl hYnorm
  have htri : eLpNorm f r P ≤ eLpNorm u r P + eLpNorm v r P + eLpNorm t r P :=
    (eLpNorm_mono_ae_real (g := u+v+t) hf.aestronglyMeasurable hpoint).trans
      ((eLpNorm_add_le hr).trans (add_le_add (eLpNorm_add_le hr) le_rfl))
  apply htri.trans ((add_le_add (add_le_add hu hv.le) ht').trans ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hC,ENNReal.ofReal_mul hβ.le,
    ENNReal.ofReal_mul hR0]
  change _ ≤ (K+ENNReal.ofReal A+ENNReal.ofReal E*H)*ENNReal.ofReal R
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR))
    (by rw [mul_comm]; exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR))) (le_of_eq (by ac_rfl))

/-- Uniform centered critical moment estimate in existential form. -/
theorem critical_field_centered_rate (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hp : α < p) (hp2 : p < 2) (hd : (d:ℝ)*(p-1)/2 < 1) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β a b : ℝ}, 0 < β → β ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b →
      α*β^α*Real.log b ≤ 1 → ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ T →
      eLpNorm (fun ω => (cutoffSol α β a b (N ω) q).toReal-1) (ENNReal.ofReal α) P ≤
        ENNReal.ofReal (C * (β + (α*β^α*Real.log b)^(1/α))) :=
  ⟨criticalRateConstant d α p T,ENNReal.toReal_nonneg,critical_field_centered_explicit hN hα hp hp2 hd T hT⟩

end StablePAM.SectionFour
