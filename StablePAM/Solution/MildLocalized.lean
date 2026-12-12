import StablePAM.Moments.SpatialCutoffMoment

/-! The unconditional mild equation, localized on void regions with growing mark cutoffs. -/
open MeasureTheory ProbabilityTheory ENNReal Set Filter
open scoped Topology
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

private lemma localized_difference {p : ℝ} (hp : 1 < p) (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (z : ℝ × (Fin d → ℝ)) (hz : 0 ≤ z.1) {B : ℝ≥0∞}
    (hB : ∀ a : ℝ, 0 < a → (∫⁻ ω, E ω * cutoffSolTop α β a (N ω) z ^ p ∂P) ≤ B)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ ω, E ω * Dfun α β a (N ω) z ^ p ∂P) ≤ 2^p * B := by
  let U := fun ω => ENNReal.ofReal (uStar α β (N ω) z)
  let V := fun ω => cutVer α β a (N ω) z
  have hU : Measurable U := ENNReal.measurable_ofReal.comp ((measurable_uStar α β).comp
    (measurable_const.prodMk N.measurable))
  have hV : Measurable V := (measurable_cutVer α β a).comp (measurable_const.prodMk N.measurable)
  have hp0 := (zero_lt_one.trans hp).le
  have hu : (∫⁻ ω, E ω * U ω ^ p ∂P) ≤ B := by
    let f := fun (k : ℕ) (ω : Ω) => ENNReal.ofReal (seqSolReal N α β invLevel z k ω) ^ p
    have hm (k : ℕ) : Measurable fun ω => E ω * f k ω := hE.mul ((ENNReal.measurable_ofReal.comp
      (measurable_seqSol N α β invLevel z k).ennreal_toReal).pow_const p)
    have hlim : ∀ᵐ ω ∂P, E ω * U ω ^ p ≤ liminf (fun k => E ω * f k ω) atTop := by
      filter_upwards [ae_tendsto_seqLimit (N := N) (P := P) (b := invLevel) (q := z) hM hα hβ
        invLevel_pos invLevel_anti hz,ae_uStar_eq (β := β) hM hα hβ hz] with ω hω hstar
      have h : Tendsto (fun k => f k ω) atTop (𝓝 (U ω ^ p)) := by
        dsimp [U]; rw [hstar]
        exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp hω)
      by_cases hzero : U ω ^ p = 0
      · simp [hzero]
      · exact (ENNReal.Tendsto.const_mul h (Or.inl hzero)).liminf_eq.symm.le
    refine (lintegral_mono_ae hlim).trans ((lintegral_liminf_le hm).trans ?_)
    apply liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    exact (lintegral_mono fun ω => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0)).trans
      (hB (invLevel k) (invLevel_pos k))
  have hv : (∫⁻ ω, E ω * V ω ^ p ∂P) ≤ B := by
    apply le_trans _ (hB a ha)
    apply lintegral_mono_ae
    filter_upwards [ae_cutVer_eq (β := β) hM] with ω hω
    simp only [V,hω a z,le_refl]
  have hpt (ω : Ω) : E ω * Dfun α β a (N ω) z ^ p ≤
      (2:ℝ≥0∞)^(p-1) * (E ω * U ω^p + E ω * V ω^p) := by
    apply (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (Dfun_le a _ _) hp0).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le))).trans_eq
    dsimp [U,V]; ring
  apply (lintegral_mono hpt).trans
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le) ENNReal.ofNat_ne_top),
    lintegral_add_left (show Measurable (fun ω => E ω * U ω ^ p) from hE.mul (hU.pow_const p))]
  apply (mul_le_mul' le_rfl (add_le_add hu hv)).trans_eq
  rw [← two_mul,← mul_assoc,show (2:ℝ≥0∞)^(p-1)*2 = 2^p by
    simpa [show 1+(p-1)=p by ring,mul_comm] using mul_rpow_self (2:ℝ≥0∞) (sub_nonneg.mpr hp.le)]

set_option maxHeartbeats 600000 in
private lemma localized_small_limit (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) {p p' γ L : ℝ}
    (hp : α < p) (hpp : p < p') (hp2 : p' < 2) (hγ : 0 ≤ γ) (hL : 1 ≤ L)
    (hg : γ*(p-α) < 1-(d:ℝ)*(p-1)/2) (hg' : γ*(p'-α) < 1-(d:ℝ)*(p'-1)/2)
    (q : ℝ × (Fin d → ℝ)) :
    let E := fun ω => voidInd (truncSet q.1 q.2 γ L) (N ω)
    Tendsto (fun a => ∫⁻ ω, E ω * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let R := truncSet q.1 q.2 γ L
  let E := fun ω => voidInd R (N ω)
  have hR := measurableSet_truncSet q.1 q.2 γ L
  have hE : Measurable E := Measurable.ite ((N.measurable_coe hR) (measurableSet_singleton 0))
    measurable_const measurable_const
  have hone (ω : Ω) : E ω ≤ 1 := by dsimp [E,voidInd]; split <;> simp
  have hM' : MeckeOn (afterSet (Ioc 0 1) 0) N (P.withDensity E) (intensity d α) := by
    apply (meckeOn_of_satisfiesMecke hM _).withDensity (voidInd R) hE
    intro ω j hj
    have hn : j ∉ R := by
      intro h
      have hp1 := Real.one_le_rpow (by linarith [norm_nonneg (j.2.1-q.2)] : 1 ≤ 1+‖j.2.1-q.2‖) hγ
      have hbound := one_le_mul_of_one_le_of_one_le hL hp1
      exact (not_lt.mpr hj.1.2) (hbound.trans_lt h.2)
    change voidInd R (N ω + Measure.dirac j) = voidInd R (N ω)
    rw [voidInd_add_dirac hR,indicator_of_mem (show j ∈ Rᶜ from hn),Pi.one_apply,mul_one]
  have hp1 := hα.trans hp
  have hp0 := (zero_lt_one.trans hp1).le
  obtain ⟨A,_,hA,hI⟩ := exists_void_cutoffSolTop_moment hM hα hβ hp (hpp.trans hp2) hγ
    (zero_le_one.trans hL) hg q.1 q.2
  obtain ⟨A',_,hA',_⟩ := exists_void_cutoffSolTop_moment hM hα hβ (hp.trans hpp) hp2 hγ
    (zero_le_one.trans hL) hg' q.1 q.2
  let F := fun (a : ℝ) (z : ℝ × (Fin d → ℝ)) =>
    ∫⁻ ω, E ω * (heat (q.1-z.1) q.2 z.2^p * Dfun α β a (N ω) z^p) ∂P
  let B := fun z : ℝ × (Fin d → ℝ) => (2:ℝ≥0∞)^p * (heat (q.1-z.1) q.2 z.2^p * spatialEnvelope q.2 A z)
  have hFm (a : ℝ) : Measurable (F a) :=
    ((hE.comp measurable_snd).mul ((measurable_heat_pow p q).mul ((measurable_Dfun_kernel α β a).pow_const p))).lintegral_prod_right'
  have hBm : Measurable B := by
    have hh : Measurable (fun z : ℝ × (Fin d → ℝ) => heat (q.1-z.1) q.2 z.2) :=
      measurable_heat_comp (by fun_prop) measurable_const measurable_snd
    have hb : Measurable (spatialEnvelope q.2 A) := by unfold spatialEnvelope; fun_prop
    exact measurable_const.mul ((hh.pow_const p).mul hb)
  have heq (a : ℝ) (z : ℝ × (Fin d → ℝ)) : F a z =
      heat (q.1-z.1) q.2 z.2^p * ∫⁻ ω, E ω * Dfun α β a (N ω) z^p ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (heat_ne_top _ _ _))]
    exact lintegral_congr fun _ => by ring
  have hIlim : Tendsto (fun a => ∫⁻ s in Ioo 0 q.1, ∫⁻ y, F a (s,y)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_setLIntegral_zero hFm _ hBm
    · change (∫⁻ s in Ioo 0 q.1, ∫⁻ y, (2:ℝ≥0∞)^p * _) ≠ ∞
      simp_rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofNat_ne_top)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofNat_ne_top) hI.ne
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      let D := fun a ω => Dfun α β a (N ω) z
      let e := (p'-p)/(p'-1)
      let e' := (p-1)/(p'-1)
      let M := (2:ℝ≥0∞)^p' * spatialEnvelope q.2 A' z
      have hef : 0 < e := div_pos (sub_pos.mpr hpp) (sub_pos.mpr (hp1.trans hpp))
      have he'f : 0 ≤ e' := div_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr (hp1.trans hpp).le)
      have hMf : M^e' ≠ ∞ := by dsimp [M,spatialEnvelope]; finiteness
      have hlim := ((ENNReal.continuous_rpow_const (y := e)).tendsto _).comp
        (tendsto_lintegral_Dfun hM hα hα2 hd hβ z.1 z.2 hz.1.1.le)
      rw [ENNReal.zero_rpow_of_pos hef] at hlim
      have hh := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hlim (Or.inr hMf))
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp0 (heat_ne_top (q.1-z.1) q.2 z.2)) :
          (0*M^e' : ℝ≥0∞) ≠ 0 ∨ _)
      simp only [zero_mul,mul_zero] at hh
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh (Eventually.of_forall fun _ => zero_le)
      filter_upwards [self_mem_nhdsWithin] with a ha
      have hD : Measurable (D a) := (measurable_Dfun_kernel α β a).comp (measurable_const.prodMk measurable_id)
      have hi := lintegral_rpow_interp (P.withDensity E) hD hp1 hpp
      rw [lintegral_withDensity_eq_lintegral_mul _ hE (hD.pow_const p),
        lintegral_withDensity_eq_lintegral_mul _ hE hD,lintegral_withDensity_eq_lintegral_mul _ hE (hD.pow_const p')] at hi
      simp only [Pi.mul_apply] at hi
      rw [heq]
      apply mul_le_mul' le_rfl (hi.trans (mul_le_mul' (ENNReal.rpow_le_rpow _ hef.le) (ENNReal.rpow_le_rpow _ he'f)))
      · exact lintegral_mono fun ω => (mul_le_mul' (hone ω) le_rfl).trans_eq (one_mul _)
      · exact localized_difference (hp1.trans hpp) hM hα hβ hE z hz.1.1.le (fun _ ha => hA' ha z hz.1.1.le hz.1.2.le) ha
    · filter_upwards [self_mem_nhdsWithin] with a ha s y hs
      rw [heq]
      apply (mul_le_mul' le_rfl (localized_difference hp1 hM hα hβ hE (s,y) hs.1.le
        (fun _ ha => hA ha (s,y) hs.1.le hs.2.le) ha)).trans_eq
      dsimp only [B]; ring
  have hlim := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hIlim
    (Or.inr (ENNReal.ofReal_ne_top (r := α*β^p/(p-α))) : (0:ℝ≥0∞) ≠ 0 ∨ condKappa α β p ≠ ∞))
    (Or.inr ENNReal.ofReal_ne_top : condKappa α β p * 0 ≠ 0 ∨
      ENNReal.ofReal (p*(2^p/(2-p)+2^(p+1)/(p-1))) ≠ ∞)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact lintegral_density_compInt_rpow_le hM hα hα2 hd hβ hp (hpp.trans hp2) q E hE hone hM' ha


/-- The finite-cutoff compensated integrals converge to the predictable mild solution
at each deterministic spacetime point, with no auxiliary conditional-moment hypothesis. -/
theorem tendstoInMeasure_mild_unconditional (hM : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β)
    {q : ℝ × (Fin d → ℝ)} (hq : 0 ≤ q.1) :
    TendstoInMeasure P (fun a ω => compInt (Gmild α β a q) (intensity d α) (N ω))
      (𝓝[>] 0) (fun ω => solLimit N α β P q ω - 1) := by
  apply tendstoInMeasure_mild_of_small hM hα hα2 hd hβ hq
  obtain ⟨γ,p,p',hγ,hγα,hp,hpp,hp2,hg,hg'⟩ := exists_spatial_moment_exponents hα hα2 hd
  have hp0 := zero_lt_one.trans (hα.trans hp)
  let R := fun L => truncSet q.1 q.2 γ L
  let E := fun L ω => voidInd (R L) (N ω)
  have hE (L : ℝ) : Measurable (E L) := Measurable.ite
    ((N.measurable_coe (measurableSet_truncSet q.1 q.2 γ L)) (measurableSet_singleton 0))
    measurable_const measurable_const
  have hbad := tendsto_prob_truncSet hM (zero_lt_one.trans hα) q.1 q.2 hγα
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ/2 := ENNReal.half_pos hδ.ne'
  obtain ⟨L,hL,hprob⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((ENNReal.tendsto_nhds_zero.mp hbad) (δ/2) hδ2)).exists
  have hn : P {ω | E L ω = 0} ≤ δ/2 := by simpa [E,R,voidInd] using hprob
  have hεp0 : ε ^ p ≠ 0 := (ENNReal.rpow_pos hε hεt).ne'
  have hεpt : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hεt
  have hsmall := (ENNReal.tendsto_nhds_zero.mp
    (localized_small_limit hM hα hα2 hd hβ hp hpp hp2 hγ hL hg hg' q))
    (ε^p*(δ/2)) (ENNReal.mul_pos hεp0 hδ2.ne')
  filter_upwards [hsmall] with a ha
  have hJ : Measurable fun ω => compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω) :=
    measurable_compInt_kernel N (measurable_Hpart α β a q measurableSet_Iic)
  have hg : Measurable fun ω => E L ω
      * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p :=
    (hE L).mul (hJ.eNorm.pow_const p)
  have hsub : {ω | ε ≤ edist (compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)) 0}
      ⊆ {ω | E L ω = 0}
        ∪ {ω | ε ^ p ≤ E L ω
          * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p} := by
    intro ω hω
    simp only [mem_ofPred_eq, edist_zero_right] at hω
    by_cases h0 : E L ω = 0
    · exact Or.inl h0
    · right
      have h1 : E L ω = 1 := by
        unfold E voidInd at h0 ⊢
        split_ifs at h0 ⊢
        · rfl
        · exact absurd rfl h0
      simp only [mem_ofPred_eq]
      rw [h1, one_mul]
      exact ENNReal.rpow_le_rpow hω hp0.le
  have hM2 : ε ^ p * P {ω | ε ^ p ≤ E L ω
      * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p} ≤ ε ^ p * (δ / 2) :=
    (mul_meas_ge_le_lintegral₀ hg.aemeasurable _).trans ha
  have hM3 := (ENNReal.mul_le_mul_iff_right hεp0 hεpt).mp hM2
  calc P {ω | ε ≤ edist (compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)) 0}
      ≤ P {ω | E L ω = 0}
        + P {ω | ε ^ p ≤ E L ω
          * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hM3
    _ = δ := ENNReal.add_halves δ

end StablePAM
