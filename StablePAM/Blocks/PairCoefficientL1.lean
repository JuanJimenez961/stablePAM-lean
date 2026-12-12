import StablePAM.Blocks.IndependentProductLimit
import StablePAM.Blocks.PairDyadicProbability

/-! First-mean convergence to the jointly measurable two-atom coefficient at all real
lower cutoffs, with the dyadic liminf specified by the manuscript. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t p : ℝ}

theorem pairCutoffCoefficient_tendsto_L1 (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hβ : 0≤β) (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1)
    (B : Measure (Fin d → ℝ)) [SFinite B] (e v : Atom (Fin d → ℝ)) (he : 0≤e.1)
    (hev : e.1≤v.1) (hv : v.1<t) (hB : (∫⁻ x,heat (t-v.1) x v.2.1 ∂B)≠∞) :
    Tendsto (fun a => eLpNorm (fun ω => (pairCutoffCoefficient α β a t B (N ω) e v).toReal -
      pairLimitCoefficient α β t (pairDyadicCutoff α p) B (N ω) e v) 1 P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Z,hL,hae⟩ := exists_pair_factor_limits hN ha hβ hp hp2 hd B e v he hev hv hB
  let H := fun (i : Fin 3) ω (a : ℝ) => pairCoefficientFactor α β t a B e v (N ω) i
  let E := fun (a:ℝ) (_:Fin 3) (f:ℝ → ℝ≥0∞) => (f a).toReal
  let D := fun (_:Fin 3) (f:ℝ → ℝ≥0∞) => liminf (fun n => (f (pairDyadicCutoff α p n)).toReal) atTop
  have mH (i) : Measurable (H i) := Measurable.of_eval (fun a => measurable_pairCoefficientFactor N α β t a B e v i)
  have mE a i : Measurable (E a i) := (measurable_pi_apply a).ennreal_toReal
  have mD i : Measurable (D i) := Measurable.liminf (fun n => (measurable_pi_apply (pairDyadicCutoff α p n)).ennreal_toReal)
  have eqD : ∀ᵐ ω ∂P,∀ i,D i (H i ω) = Z i ω := hae.mono (fun _ h i => (h i).liminf_eq)
  have h1p : (1:ℝ≥0∞)≤ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal (ha.trans hp).le
  have err (i) : Tendsto (fun a => ∫⁻ ω,‖E a i (H i ω)-D i (H i ω)‖ₑ ∂P) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL i) (fun _ => zero_le)
    intro a
    change (∫⁻ ω,‖E a i (H i ω)-D i (H i ω)‖ₑ ∂P) ≤ _
    rw [← eLpNorm_one_eq_lintegral_eNorm (μ := P) (f := fun ω => E a i (H i ω)-D i (H i ω)) (((mE a i).comp (mH i)).sub ((mD i).comp (mH i))).aestronglyMeasurable]
    apply (eLpNorm_le_eLpNorm_of_exponent_le h1p).trans_eq
    exact eLpNorm_congr_ae (eqD.mono fun ω h => by change E a i (H i ω)-D i (H i ω) = E a i (H i ω)-Z i ω; rw [h i])
  let Q := fun i => ∫⁻ ω,‖D i (H i ω)‖ₑ ∂P
  have hQ i : Q i ≠ ∞ := by
    have h := (Lp.memLp (Z i)).mono_exponent h1p
    have hn := h.eLpNorm_lt_top.ne
    rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable] at hn
    exact (lintegral_congr_ae (eqD.mono fun ω hw => congrArg (fun x : ℝ => ‖x‖ₑ) (hw i))).trans_ne hn
  let M := 1+∑ i,Q i
  have hM : M≠∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.sum_ne_top.mpr (fun i _ => hQ i)⟩
  have low i : Q i ≤ ∑ j,Q j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  have cap : ∀ᶠ a in 𝓝[>] (0:ℝ),∀ i,(∫⁻ ω,‖E a i (H i ω)‖ₑ ∂P)≤M := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [(err i).eventually_lt_const (show (0:ℝ≥0∞)<1 from zero_lt_one)] with a harr
    have tri := lintegral_mono (μ := P) (fun ω => (eNorm_add_le (E a i (H i ω)-D i (H i ω)) (D i (H i ω))))
    simp only [sub_add_cancel] at tri
    rw [lintegral_add_left (f := fun ω => ‖E a i (H i ω)-D i (H i ω)‖ₑ) ((((mE a i).comp (mH i)).sub ((mD i).comp (mH i))).eNorm)] at tri
    exact tri.trans (add_le_add harr.le (low i))
  have hh := tendsto_lintegral_independent_product_error (iIndepFun_pairCoefficientFactors hN β t B e v hev) mH E D mE mD hM cap
    (fun i => (low i).trans (le_add_left le_rfl)) err
  let c := Real.exp (-(massTop α β 1*t))
  have hscale := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) hh (Or.inr (by finiteness))
  have heq := ae_pairLimitCoefficient_product hN ha hβ hp B e v he hev hv hB hae
  rw [mul_zero] at hscale
  apply hscale.congr
  intro a
  have mc := (measurable_pairCutoffCoefficient N α β a t B (measurable_const (a := e)) (measurable_const (a := v))).ennreal_toReal
  have ml := measurable_pairLimitCoefficient N α β t (pairDyadicCutoff α p) B (measurable_const (a := e)) (measurable_const (a := v))
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun ω => (pairCutoffCoefficient α β a t B (N ω) e v).toReal - pairLimitCoefficient α β t (pairDyadicCutoff α p) B (N ω) e v) (mc.sub ml).aestronglyMeasurable,← lintegral_const_mul' _ _ (by finiteness : ‖c‖ₑ≠∞)]
  apply lintegral_congr_ae
  filter_upwards [heq,eqD] with ω hw hh
  have hF : (pairCutoffCoefficient α β a t B (N ω) e v).toReal = c*∏ i,E a i (H i ω) := by
    simp [c,E,H,pairCutoffCoefficient,pairCoefficientFactor,Fin.prod_univ_three,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,mul_assoc]
  rw [hF,hw.1]
  change ‖c‖ₑ * ‖(∏ i,E a i (H i ω))-(∏ i,D i (H i ω))‖ₑ = ‖c * (∏ i,E a i (H i ω)) - c * (∏ i,Z i ω)‖ₑ
  simp only [hh,← eNorm_mul,mul_sub]

end StablePAM
