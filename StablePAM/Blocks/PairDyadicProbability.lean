import StablePAM.Blocks.PairCutoffProbabilityUniform
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The dyadic limits of the three small-noise factors and their coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t p : ℝ}

private theorem dyadic_mem (hp : 0<p) (hαp : α<p) (n : ℕ) : pairDyadicCutoff α p n ∈ Ioc (0:ℝ) 1 := by
  unfold pairDyadicCutoff
  have hb := Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) (-p/(p-α))
  exact ⟨pow_pos hb _,pow_le_one₀ hb.le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sub_nonneg.mpr hαp.le)))⟩

private theorem dyadic_summable {U : ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hp : 1<p) (hαp : α<p) {D : ℝ≥0∞} (hD : D≠∞)
    (H : ∀ a ∈ Ioc (0:ℝ) 1, eLpNorm (fun ω => U a ω-Z ω) (ENNReal.ofReal p) P ≤
      (D*ENNReal.ofReal (a^(p-α)))^(1/p)) :
    ∀ᵐ ω ∂P,Tendsto (fun n => U (pairDyadicCutoff α p n) ω) atTop (𝓝 (Z ω)) := by
  have hp0 := zero_lt_one.trans hp
  have hpow (n : ℕ) : ((pairDyadicCutoff α p n)^(p-α))^(1/p) = ((1/2:ℝ)^n) := by
    rw [pairDyadicCutoff_eq,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (-((n:ℝ))*p/(p-α)*(p-α)*(1/p)) = -1*(n:ℝ) by field_simp,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg_one,one_div]
  have hs : (∑' n,eLpNorm (fun ω => U (pairDyadicCutoff α p n) ω-Z ω) (ENNReal.ofReal p) P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := D^(1/p)*(∑' n, ENNReal.ofReal ((1/2:ℝ)^n))) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le hD)
      (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).tsum_ofReal_ne_top) ?_
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro n
    refine (H _ (dyadic_mem hp0 hαp n)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (dyadic_mem hp0 hαp n).1.le _) (one_div_pos.mpr hp0).le,hpow]
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by simpa using hp.le : 1≤ENNReal.ofReal p) hs] with ω hω
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hω.tendsto_atTop_zero

/-- All cutoff factors have jointly chosen Lᵖ limits. At the specified dyadic cutoffs
the three coordinates converge simultaneously almost surely. -/
theorem exists_pair_factor_limits (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1)
    (B : Measure (Fin d → ℝ)) [SFinite B] (e v : Atom (Fin d → ℝ)) (he : 0≤e.1) (hev : e.1≤v.1) (hv : v.1<t)
    (hB : (∫⁻ x,heat (t-v.1) x v.2.1 ∂B)≠∞) :
    ∃ Z : Fin 3 → Lp ℝ (ENNReal.ofReal p) P,
      (∀ i, Tendsto (fun a => eLpNorm (fun ω => (pairCoefficientFactor α β t a B e v (N ω) i).toReal -
        Z i ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ i,Tendsto (fun n => (pairCoefficientFactor α β t (pairDyadicCutoff α p n) B e v (N ω) i).toReal)
        atTop (𝓝 (Z i ω))) := by
  let M := max 1 (β^p)
  let U := fun (i : Fin 3) a ω => (pairCoefficientFactor α β t a B e v (N ω) i).toReal
  have H (i : Fin 3) : ∃ (Z : Lp ℝ (ENNReal.ofReal p) P) (W : ℝ≥0∞), W ≠ ∞ ∧
      (∀ a ∈ Ioc (0:ℝ) 1, eLpNorm (fun ω => U i a ω-Z ω) (ENNReal.ofReal p) P ≤
        (W*ENNReal.ofReal (a^(p-α)))^(1/p)) ∧
      Tendsto (fun a => eLpNorm (fun ω => U i a ω-Z ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
    fin_cases i
    · obtain ⟨Z,_,hc,hl⟩ := bounded_small_field_limit hN ha hβ (le_refl β) hp hp2 hd (e.1,e.2.1) he
      exact ⟨Z,_,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,hc,hl⟩
    · obtain ⟨Z,_,hc,hl⟩ := bounded_small_kernel_limit hN ha hβ (le_refl β) hp hp2 hd e.2.1 (v.1,v.2.1) hev
      exact ⟨Z,_,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans (ha.trans hp)).le ENNReal.ofReal_ne_top)),hc,hl⟩
    · obtain ⟨Z,_,hc,hl⟩ := bounded_integrated_kernel_limit hN ha hβ (le_max_left 1 (β^p)) (le_max_right 1 (β^p)) hp hp2 hd hv v.2.1 B hB
      exact ⟨Z,_,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans (ha.trans hp)).le hB)),hc,hl⟩
  choose Z W hW hc hl using H
  exact ⟨Z,hl,ae_all_iff.mpr (fun i => dyadic_summable (ha.trans hp) hp (hW i) (hc i))⟩

/-- The actual dyadic coefficient converges to the indicated product of the three limits. -/
theorem ae_pairLimitCoefficient_product (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hp : α<p) (B : Measure (Fin d → ℝ)) [SFinite B]
    (e v : Atom (Fin d → ℝ)) (he : 0≤e.1) (hev : e.1≤v.1) (hv : v.1<t)
    (hB : (∫⁻ x,heat (t-v.1) x v.2.1 ∂B)≠∞) {Z : Fin 3 → Ω → ℝ}
    (hZ : ∀ᵐ ω ∂P, ∀ i,Tendsto (fun n => (pairCoefficientFactor α β t (pairDyadicCutoff α p n) B e v (N ω) i).toReal)
        atTop (𝓝 (Z i ω))) :
    ∀ᵐ ω ∂P, let c := Real.exp (-(massTop α β 1*t)) * ∏ i,Z i ω
      (pairLimitCoefficient α β t (pairDyadicCutoff α p) B (N ω) e v = c) ∧
      Tendsto (fun n => (pairCutoffCoefficient α β (pairDyadicCutoff α p n) t B (N ω) e v).toReal) atTop (𝓝 c) := by
  let k := pairDyadicCutoff α p
  let U := fun n i ω => pairCoefficientFactor α β t (k n) B e v (N ω) i
  let C := fun n ω => pairCutoffCoefficient α β (k n) t B (N ω) e v
  let D := Real.exp (-(massTop α β 1*t))
  have hn (n : ℕ) : ∀ᵐ ω ∂P, ∀ i : Fin 3, U n i ω < ∞ := by
    have hk := dyadic_mem (zero_lt_one.trans (ha.trans hp)) hp n
    apply ae_all_iff.mpr
    intro i
    apply ae_lt_top (measurable_pairCoefficientFactor N α β t (k n) B e v i)
    fin_cases i
    · exact (lintegral_cutoffSol hN ha hβ hk.1 hk.2 he e.2.1).trans_ne ENNReal.one_ne_top
    · exact (lintegral_cutoffKernel hN ha hβ hk.1 hk.2 hev v.2.1 e.2.1).trans_ne ENNReal.ofReal_ne_top
    · change (∫⁻ ω, ∫⁻ x, cutoffKernel α β (k n) 1 (N ω) v.1 v.2.1 (t,x) ∂B ∂P) ≠ ∞
      rw [lintegral_lintegral_swap (f := fun ω x => cutoffKernel α β (k n) 1 (N ω) v.1 v.2.1 (t,x))
        (((measurable_cutoffKernel (N := N) (α := α) (β := β) (a := k n) (b := 1) v.1 v.2.1).comp
          ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable)]
      refine Eq.trans_ne ?_ hB
      apply lintegral_congr
      intro x
      exact lintegral_cutoffKernel hN ha hβ hk.1 hk.2 hv.le x v.2.1
  filter_upwards [hZ,ae_all_iff.mpr hn] with ω hz hf
  have hc : Tendsto (fun n => (C n ω).toReal) atTop (𝓝 (D * ∏ i,Z i ω)) := by
    have H := ((hz 0).mul (hz 1)).mul (hz 2)
    rw [Fin.prod_univ_three]
    apply (H.const_mul D).congr
    intro n
    change D * (((cutoffSol α β (k n) 1 (N ω) (e.1,e.2.1)).toReal *
      (cutoffKernel α β (k n) 1 (N ω) e.1 e.2.1 (v.1,v.2.1)).toReal) *
      (∫⁻ x,cutoffKernel α β (k n) 1 (N ω) v.1 v.2.1 (t,x) ∂B).toReal) = _
    simp only [C,D,pairCutoffCoefficient,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    ring
  refine ⟨?_,hc⟩
  have hC (n) : C n ω ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hf n 0).ne (hf n 1).ne)) (hf n 2).ne
  have hE := ENNReal.tendsto_ofReal hc
  simp only [ENNReal.ofReal_toReal (hC _)] at hE
  have hnon := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0:ℝ))) hc fun _ => ENNReal.toReal_nonneg
  change (liminf (fun n => C n ω) atTop).toReal = _
  rw [hE.liminf_eq,ENNReal.toReal_ofReal hnon]

/-- Manuscript Lemma 5.8(ii), including the case of zero terminal heat mass. -/
theorem pairLimitCoefficient_probability {β₀ : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hb : β≤β₀) (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1)
    (B : Set (Fin d → ℝ)) (e v : Atom (Fin d → ℝ)) (he : 0≤e.1) (hev : e.1≤v.1) (hv : v.1<t) :
    (2*pairProbabilityK d α p β₀ t)^(-3*p/(p-1)) ≤ P.real {ω |
      Real.exp (-(α*β₀*t/(α-1))) * (heat (v.1-e.1) v.2.1 e.2.1).toReal *
      (∫⁻ x in B, heat (t-v.1) x v.2.1).toReal / 8 ≤
      pairLimitCoefficient α β t (pairDyadicCutoff α p) (volume.restrict B) (N ω) e v} := by
  let W := volume.restrict B
  let a := pairDyadicCutoff α p
  let Y := fun n ω => (pairCutoffCoefficient α β (a n) t W (N ω) e v).toReal
  let V := fun ω => pairLimitCoefficient α β t a W (N ω) e v
  let q := Real.exp (-(α*β₀*t/(α-1))) * (heat (v.1-e.1) v.2.1 e.2.1).toReal *
      (∫⁻ x in B,heat (t-v.1) x v.2.1).toReal/8
  let L := (2*pairProbabilityK d α p β₀ t)^(-3*p/(p-1))
  have hB : (∫⁻ x,heat (t-v.1) x v.2.1 ∂W)≠∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    apply (setLIntegral_le_lintegral _ _).trans_eq
    simpa only [heat_comm (t-v.1) _ v.2.1] using heat_lintegral_eq_one (sub_pos.mpr hv) v.2.1
  obtain ⟨Z,_,hZ⟩ := exists_pair_factor_limits hN ha hβ hp hp2 hd W e v he hev hv hB
  have hz := ae_pairLimitCoefficient_product hN ha hβ hp W e v he hev hv hB hZ
  have hmY n : Measurable (Y n) := (measurable_pairCutoffCoefficient N α β (a n) t W measurable_const measurable_const).ennreal_toReal
  have hmV : Measurable V := measurable_pairLimitCoefficient N α β t a W measurable_const measurable_const
  have hconv : ∀ᵐ ω ∂P,Tendsto (fun n => Y n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hz] with ω hω
    change Tendsto _ _ (𝓝 (pairLimitCoefficient α β t (pairDyadicCutoff α p) W (N ω) e v))
    rw [hω.1]
    exact hω.2
  have H := (tendstoInDistribution_of_ae_tendsto (fun n => (hmY n).aemeasurable) hmV.aemeasurable hconv).tendsto
  have Hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto H (F := Ici q) isClosed_Ici
  change limsup (fun n => (P.map (Y n)) (Ici q)) atTop ≤ (P.map V) (Ici q) at Hport
  have Hlo (n : ℕ) : ENNReal.ofReal L ≤ (P.map (Y n)) (Ici q) := by
    rw [Measure.map_apply (hmY n) measurableSet_Ici]
    have he := ENNReal.ofReal_le_ofReal (pairCutoffCoefficient_probability hN ha hβ hb
      (dyadic_mem (zero_lt_one.trans (ha.trans hp)) hp n) hp hp2 hd B e v he hev hv)
    change ENNReal.ofReal L ≤ P {ω | q ≤ Y n ω}
    simpa only [L,q,Y,W,a,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using he
  have hl := (le_limsup_of_frequently_le ((Eventually.of_forall Hlo).frequently (f := atTop))).trans Hport
  rw [Measure.map_apply hmV measurableSet_Ici] at hl
  have hp0 : 0 ≤ L := by dsimp [L,pairProbabilityK]; positivity
  change L ≤ (P (V ⁻¹' Ici q)).toReal
  simpa only [ENNReal.toReal_ofReal hp0] using ENNReal.toReal_mono (measure_ne_top _ _) hl

end StablePAM
