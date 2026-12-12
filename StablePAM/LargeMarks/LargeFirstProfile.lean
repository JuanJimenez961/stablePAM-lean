import StablePAM.Moments.Moment218
import StablePAM.Solution.KernelIndependence
import StablePAM.Moments.SmallMarkBounds
import Mathlib.Probability.Independence.Integration

/-! Annealed estimates for the small-band coefficient of the first large-mark integral. -/
open MeasureTheory ProbabilityTheory ENNReal Set Function
namespace StablePAM
private abbrev Pt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (At d)} [IsSFiniteKernel N] {α β a s t T : ℝ}

/-- Small-mark multiplier at the inserted large atom, before its own mark weight
and time indicator are applied. -/
noncomputable def largeFirstProfile (α β a : ℝ) (r q : Pt d) (m : Measure (At d)) : ℝ≥0∞ :=
  let m₀ := m.restrict (markSet (Ioc a 1))
  let c := mass α β a 1
  solK heat (weightAll β) c m₀ r q * sol heat (weightAll β) 0 (fun _ => 1) c m₀ r

theorem largeFirstProfile_eq_cutoff (α β a : ℝ) (r q : Pt d) (m : Measure (At d)) :
    largeFirstProfile α β a r q m =
      cutoffKernel α β a 1 m r.1 r.2 q * cutoffSol α β a 1 m r := by
  exact congrArg₂ (·*·) (sol_indicator heat (weightAll β) r.1 (kprof heat r.1 r.2)
    measurableSet_Ioc (mass α β a 1) m q).symm (sol_indicator heat (weightAll β) 0 (fun _ => 1)
    measurableSet_Ioc (mass α β a 1) m r).symm

theorem measurable_largeFirstProfile (N : Kernel Ω (At d)) [IsSFiniteKernel N] (α β a : ℝ) (q : Pt d) :
    Measurable (fun v : Pt d × Ω => largeFirstProfile α β a v.1 q (N v.2)) := by
  simp only [largeFirstProfile_eq_cutoff]
  have hk := (measurable_solK_kernel heat (weight β a 1) measurable_heat (measurable_weight ..) (mass α β a 1) N).comp
    (show Measurable (fun v : Pt d × Ω => ((v.1,q),v.2)) from (measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact hk.mul measurable_cutoffSol

attribute [local irreducible] sol finitize
/-- The two factors see disjoint open intervals, including when an endpoint is itself
a deterministic integration time. -/
theorem indepFun_cutoffKernel_cutoffSol (hN : SatisfiesMecke N P (intensity d α))
    (β a s t : ℝ) (y x : Fin d → ℝ) :
    IndepFun (fun ω => cutoffKernel α β a 1 (N ω) s y (t,x))
      (fun ω => cutoffSol α β a 1 (N ω) (s,y)) P := by
  let A : Set (At d) := Prod.fst ⁻¹' Ioo s t
  let B : Set (At d) := Prod.fst ⁻¹' Ioo 0 s
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_fst
  have hB : MeasurableSet B := measurableSet_Ioo.preimage measurable_fst
  let F := fun m : Measure (At d) => cutoffKernel α β a 1 (finitize ((intensity d α).restrict A) m) s y (t,x)
  let G := fun m : Measure (At d) => cutoffSol α β a 1 (finitize ((intensity d α).restrict B) m) (s,y)
  have hmF : Measurable F := (measurable_cutoffKernel (N := finitize ((intensity d α).restrict A)) s y).comp
    (measurable_const.prodMk measurable_id)
  have hmG : Measurable G := (measurable_cutoffSol (N := finitize ((intensity d α).restrict B))).comp
    (measurable_const.prodMk measurable_id)
  have hD : Disjoint A B := (Set.disjoint_left.mpr (fun z (hz : z ∈ Ioo s t) (hz' : z ∈ Ioo 0 s) =>
    hz.1.not_gt hz'.2)).preimage Prod.fst
  apply ((indepFun_restrict_config hN hA hB hD).comp hmF hmG).congr
  · filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hA)] with ω h
    simp only [Kernel.restrict_apply] at h
    change cutoffKernel α β a 1 (finitize _ ((N ω).restrict A)) s y (t,x) = _
    rw [h]
    exact sol_restrict_open_time heat _ _ _ _ s (t,x)
  · filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hB)] with ω h
    simp only [Kernel.restrict_apply] at h
    change cutoffSol α β a 1 (finitize _ ((N ω).restrict B)) (s,y) = _
    rw [h]
    exact sol_restrict_open_time heat _ _ _ _ 0 (s,y)

theorem lintegral_largeFirstProfile (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hac : 0<a) (ha1 : a≤1) (hs : 0≤s) (hst : s≤t) (y x : Fin d → ℝ) :
    (∫⁻ ω, largeFirstProfile α β a (s,y) (t,x) (N ω) ∂P) = heat (t-s) x y := by
  simp_rw [largeFirstProfile_eq_cutoff]
  apply (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((measurable_cutoffKernel (N := N) s y).comp (measurable_const.prodMk measurable_id))
    (measurable_cutoffSol.comp (measurable_const.prodMk measurable_id)) (indepFun_cutoffKernel_cutoffSol hN β a s t y x)).trans
  dsimp only [comp_apply,id_eq]
  rw [lintegral_cutoffKernel hN ha hβ hac ha1 hst,lintegral_cutoffSol hN ha hβ hac ha1 hs,mul_one]

theorem ae_largeFirstProfile_lt_top (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hac : 0<a) (ha1 : a≤1) (hs : 0≤s) (hst : s≤t) (y x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, largeFirstProfile α β a (s,y) (t,x) (N ω) < ∞ :=
  ae_lt_top ((measurable_largeFirstProfile N α β a (t,x)).comp (measurable_const.prodMk measurable_id))
    ((lintegral_largeFirstProfile hN ha hβ hac ha1 hs hst y x).trans_ne ENNReal.ofReal_ne_top)

/-- A common bound at horizon T; its dependence on the upper moment exponent is
deterministic and independent of the lower mark cutoff. -/
noncomputable def largeFirstProfileConstant (d : ℕ) (α T : ℝ) : ℝ :=
  let p := upperExponent d α
  let K := α/(p-α)
  ((2*Real.exp (momentRate d (p-1) (4*K)*T)) *
    (2*Real.exp (momentRate d (p-1) K*T)))^(α/p)

theorem lintegral_largeFirstProfile_rpow_le (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (hβ1 : β≤1)
    (hac : 0<a) (ha1 : a≤1) (hs : 0≤s) (hst : s≤t) (htT : t≤T) (y x : Fin d → ℝ) :
    (∫⁻ ω, largeFirstProfile α β a (s,y) (t,x) (N ω)^α ∂P) ≤
      ENNReal.ofReal (largeFirstProfileConstant d α T) * heat (t-s) x y^α := by
  let p := upperExponent d α
  let K := α/(p-α)
  obtain ⟨hp,hp2,hpd⟩ := upperExponent_spec ha2 hd
  have hp' : α<p := hp
  have hK : 0≤K := div_nonneg (zero_lt_one.trans ha).le (sub_pos.mpr hp').le
  have hp0 : 0<p := zero_lt_one.trans (ha.trans hp')
  have hθ : 0<p-1 := sub_pos.mpr (ha.trans hp')
  have hθ1 : p-1<1 := by dsimp [p]; linarith
  have hk0 := mass_nonneg ha hβ hac ha1
  have hmass := lintegral_weight ha hβ hac ha1
  have hw : (∫⁻ z, weight β a 1 z^(1+(p-1)) ∂levyMeasure α) ≤ ENNReal.ofReal K := by
    rw [show 1+(p-1)=p by ring]
    apply (lintegral_weight_rpow_le (zero_lt_one.trans ha).le hβ hac.le hp').trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.one_rpow,mul_one,show α*β^p/(p-α)=K*β^p by dsimp [K]; ring]
    exact mul_le_of_le_one_right hK (Real.rpow_le_one hβ hβ1 hp0.le)
  let F := fun ω => cutoffKernel α β a 1 (N ω) s y (t,x)
  let G := fun ω => cutoffSol α β a 1 (N ω) (s,y)
  have hF : Measurable F := (measurable_cutoffKernel (N := N) s y).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_cutoffSol (N := N)).comp (measurable_const.prodMk measurable_id)
  have hi : IndepFun F G P := indepFun_cutoffKernel_cutoffSol hN β a s t y x
  let CF := 2*Real.exp (momentRate d (p-1) (4*K)*T)
  let CG := 2*Real.exp (momentRate d (p-1) K*T)
  have hFmom : (∫⁻ ω, F ω^p ∂P) ≤ ENNReal.ofReal CF * heat (t-s) x y^p := by
    have H := lintegral_solK_heat_rpow_le (meckeAfter_of_satisfiesMecke hN s) (measurable_weight β a 1)
      hk0 hmass hθ hθ1 hpd hK hw y (t,x) hst
    simp only [measure_univ,one_mul,show 1+(p-1)=p by ring] at H
    apply H.trans
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) le_rfl
    have hrate := momentRate_pos (mul_nonneg (by norm_num : (0:ℝ)≤4) hK) hpd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp; linarith : (t,x).1-s≤T) hrate.le)) (by norm_num)
  have hGmom : (∫⁻ ω, G ω^p ∂P) ≤ ENNReal.ofReal CG := by
    have H := lintegral_sol_heat_rpow_le hN (measurable_weight β a 1) hk0 hmass hθ hθ1 hpd hK hw (s,y) hs
    simp only [show 1+(p-1)=p by ring] at H
    exact H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hst.trans htT) (momentRate_pos hK hpd).le)) (by norm_num)))
  have hpow : (∫⁻ ω, (F ω*G ω)^p ∂P) ≤ ENNReal.ofReal (CF*CG) * heat (t-s) x y^p := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hF.pow_const p) (hG.pow_const p)
      (hi.comp (φ := fun u : ℝ≥0∞ => u^p) (ψ := fun u : ℝ≥0∞ => u^p) (measurable_id.pow_const p) (measurable_id.pow_const p))
    apply he.le.trans ((mul_le_mul' hFmom hGmom).trans_eq _)
    have hCF : 0 ≤ CF := by dsimp [CF]; positivity
    rw [ENNReal.ofReal_mul hCF (q := CG)]
    ac_rfl
  have hr := div_nonneg (zero_lt_one.trans ha).le hp0.le
  have hmprod : Measurable (fun ω => F ω * G ω) := hF.mul hG
  have hly := lintegral_rpow_le_rpow_lintegral_mul (μ := P) hmprod (zero_lt_one.trans ha) hp'
  simp only [measure_univ,ENNReal.one_rpow,mul_one] at hly
  simp_rw [largeFirstProfile_eq_cutoff]
  apply hly.trans ((ENNReal.rpow_le_rpow hpow hr).trans_eq _)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul,show p*(α/p)=α by field_simp,
    ENNReal.ofReal_rpow_of_nonneg (by dsimp [CF,CG]; positivity) hr]
  rfl

end StablePAM
