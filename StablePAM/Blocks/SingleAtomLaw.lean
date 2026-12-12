import StablePAM.Noise.DisjointNoise
import PoissonRM.Uniqueness

/-! The unnormalised law of a Poisson restriction on the event that it has one atom. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace StablePAM
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} {N : Kernel Ω S}

theorem lintegral_single_atom (hN : SatisfiesMecke N P μ) {A : Set S}
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    {f : Measure S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in {ω | N ω A = 1}, f ((N ω).restrict A) ∂P)
      = ENNReal.ofReal (Real.exp (-(μ A).toReal)) * ∫⁻ p in A, f (Measure.dirac p) ∂μ := by
  classical
  have hcount (c : ℝ≥0∞) : MeasurableSet {ω | N ω A = c} := N.measurable_coe hA (measurableSet_singleton c)
  let F := fun (p : S) (m : Measure S) => if p ∈ A ∧ m A = 1 then f (m.restrict A) else 0
  have hm : Measurable (Function.uncurry F) := by
    exact Measurable.ite ((hA.preimage measurable_fst).inter
      (((Measure.measurable_coe hA).comp measurable_snd) (measurableSet_singleton 1)))
      (hf.comp ((measurable_restrict_measure hA).comp measurable_snd)) measurable_const
  have compm (g : S × Ω → Measure S) (hg : Measurable g) :
      Measurable (fun v : S × Ω => F v.1 (g v)) := hm.comp (measurable_fst.prodMk hg)
  have M := hN.mecke F (compm _ (N.measurable.comp measurable_snd))
    (compm _ ((N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
  have left (ω) : (∫⁻ p, F p (N ω) ∂N ω) = if N ω A=1 then f ((N ω).restrict A) else 0 := by
    by_cases he : N ω A=1
    · simp only [F,he,and_true,ite_true]
      change (∫⁻ p, A.indicator (fun _ => f ((N ω).restrict A)) p ∂N ω)=_
      rw [lintegral_indicator_const hA,he,mul_one]
    · simp [F,he]
  have right (p) : (∫⁻ ω, F p (N ω+Measure.dirac p) ∂P) =
      A.indicator (fun p => f (Measure.dirac p)*P {ω | N ω A=0}) p := by
    by_cases hp : p∈A
    · rw [indicator_of_mem hp,← lintegral_indicator_const (hcount 0)]
      apply lintegral_congr; intro ω
      have he : (N ω+Measure.dirac p) A = N ω A + 1 := by
        rw [add_apply,Measure.dirac_apply' _ hA,indicator_of_mem hp]; rfl
      by_cases hz : N ω A=0
      · simp [F,hp,he,hz,Measure.restrict_add,Measure.restrict_eq_zero.mpr hz,restrict_dirac' hA]
      · have hn : N ω A+1 ≠ 1 := by
          intro h; apply hz
          exact (ENNReal.add_left_inj (by simp : (1:ℝ≥0∞) ≠ ⊤)).mp (h.trans (zero_add 1).symm)
        simp [F,hp,he,hn,hz]
    · simp [F,hp]
  simp_rw [left,right] at M
  rw [lintegral_indicator hA,lintegral_mul_const' _ _ (measure_ne_top _ _),measure_count_eq_zero hN hA hfin] at M
  rw [← lintegral_indicator (hcount 1),mul_comm]
  simpa only [Set.indicator,Set.mem_ofPred_eq] using M


/-- The law on the one-atom slice is the Dirac pushforward of the intensity,
multiplied by the void probability. -/
theorem single_atom_restriction_law (hN : SatisfiesMecke N P μ) {A : Set S}
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) :
    (P.map (fun ω => (N ω).restrict A)).restrict {m : Measure S | m univ = 1}
      = ENNReal.ofReal (Real.exp (-(μ A).toReal)) • ((μ.restrict A).map Measure.dirac) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : MeasurableSet {m : Measure S | m univ=1} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  have hres : Measurable (fun ω => (N ω).restrict A) := (measurable_restrict_measure hA).comp N.measurable
  rw [setLIntegral_map hm hf hres,
    lintegral_smul_measure,lintegral_map hf Measure.measurable_dirac]
  simpa only [Measure.restrict_apply_univ,preimage_ofPred_eq,smul_eq_mul] using lintegral_single_atom hN hA hfin hf

/-- Two disjoint one-atom windows have the product intensity for their locations,
with precisely the two void-probability factors. -/
theorem pair_single_atom_restriction_law {X : Type*} [MeasurableSpace X]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {μ : Measure (Atom X)} [SigmaFinite μ]
    (hN : SatisfiesMecke N P μ) {A B : Set (Atom X)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAd : μ A ≠ ⊤) (hBd : μ B ≠ ⊤) (hd : μ (A∩B)=0) :
    (P.map (fun ω => ((N ω).restrict A,(N ω).restrict B))).restrict
      ({m : Measure (Atom X) | m univ=1} ×ˢ {m | m univ=1})
    = (ENNReal.ofReal (Real.exp (-(μ A).toReal))*ENNReal.ofReal (Real.exp (-(μ B).toReal))) •
      (((μ.restrict A).prod (μ.restrict B)).map (Prod.map Measure.dirac Measure.dirac)) := by
  have hma : Measurable (fun ω => (N ω).restrict A) := (measurable_restrict_measure hA).comp N.measurable
  have hmb : Measurable (fun ω => (N ω).restrict B) := (measurable_restrict_measure hB).comp N.measurable
  have H := (indepFun_restrict_noise hN hA hB hd).map_prod_eq_prod_map_map hma.aemeasurable hmb.aemeasurable
  rw [H,← Measure.prod_restrict,single_atom_restriction_law hN hA hAd,
    single_atom_restriction_law hN hB hBd,Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.map_prod_map _ _ Measure.measurable_dirac Measure.measurable_dirac]

end StablePAM
