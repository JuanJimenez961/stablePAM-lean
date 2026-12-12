import StablePAM.Comparison.CutoffMMartingale
import StablePAM.Solution.UsualPredictable

/-! The cutoff martingale on its manuscript filtration, with time restricted to [0,t]. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology NNReal
namespace StablePAM.SectionFour

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
  {α β a b R t : ℝ}

private abbrev observation (s : ℝ) : Set (Atom (Fin d → ℝ)) :=
  Prod.fst ⁻¹' Ioc 0 s

private lemma compensatedM_observed (s : ℝ≥0) (n : Measure (Atom (Fin d → ℝ))) :
    compensatedM α β a b R t s (n.restrict (observation s)) = compensatedM α β a b R t s n := by
  have hfield (q : ℝ × (Fin d → ℝ)) (hq : q.1 ≤ s) :
      cutoffSol α β a b (n.restrict (observation s)) q = cutoffSol α β a b n q := by
    have he : strictPast s (n.restrict (observation s)) = strictPast s n := by
      apply Measure.restrict_restrict_of_subset
      exact fun z h => ⟨h.1,h.2.le⟩
    unfold cutoffSol sol
    apply congrArg (_ * ·)
    apply tsum_congr
    intro k
    rw [← chain_strictPast _ _ _ s _ k q hq,he,chain_strictPast _ _ _ s _ k q hq]
  have hw : stoppedWeight α β a b R t s (n.restrict (observation s)) = stoppedWeight α β a b R t s n := by
    funext z
    by_cases hz : z.1 ∈ Ioc 0 (s:ℝ)
    · simp [stoppedWeight,hz,hfield (z.1,z.2.1) hz.2]
    · simp [stoppedWeight,hz]
  simp only [compensatedM,hw,← lintegral_indicator (measurableSet_Ioc.preimage measurable_fst :
    MeasurableSet (observation (d := d) s))]
  congr 3
  apply lintegral_congr
  intro z
  by_cases hz : z.1 ∈ Ioc 0 (s:ℝ) <;> simp [observation,hz,stoppedWeight]

/-- Usual augmentation of the positive-time noise, evaluated on the manuscript horizon. -/
noncomputable def usualHorizonNoise (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω) (t : ℝ) :
    Filtration (Icc (0:ℝ) t) mΩ where
  seq s := usualAugmentation (positiveNoiseFiltration N) P ⟨s,s.2.1⟩
  mono' _ _ hij := (usualAugmentation (positiveNoiseFiltration N) P).mono hij
  le' _ := (usualAugmentation (positiveNoiseFiltration N) P).le _

private lemma rawPositive_le_old (r : Icc (0:ℝ) t) :
    positiveNoiseFiltration N ⟨r,r.2.1⟩ ≤ noiseFiltration N t r := by
  rintro _ ⟨B,hB,rfl⟩
  let A := observation (d := d) (r:ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  refine ⟨(fun n : Measure (Atom (Fin d → ℝ)) => n.restrict A) ⁻¹' B,
    (measurable_restrict_measure hA) hB,?_⟩
  ext ω
  change ((N ω).restrict {z | z.1 ≤ (r:ℝ)}).restrict A ∈ B ↔ (N ω).restrict A ∈ B
  rw [Measure.restrict_restrict_of_subset (show A ⊆ {z | z.1 ≤ (r:ℝ)} from fun _ h => h.2)]

private lemma usual_adapted (hN : SatisfiesMecke N P (intensity d α)) :
    StronglyAdapted (usualHorizonNoise N P t) (fun s ω => compensatedM α β a b R t s (N ω)) := by
  intro r
  let s : ℝ≥0 := ⟨r,r.2.1⟩
  let F := positiveNoiseFiltration N
  let X := fun ω => compensatedM α β a b R t s (N ω)
  let K := fun ω => compensatedM α β a b R t s (finitize (intensity d α) ((N ω).restrict (observation s)))
  have hK : Measurable[F s] K :=
    (measurable_compensatedM (N := finitize (intensity d α))).comp (Measurable.of_comap_le le_rfl)
  have he : X =ᵐ[P] K := by
    have hfin := ae_all_iff.mpr fun j => ae_count_lt_top hN (measurableSet_finPart _ j) (measure_finPart_ne_top _ j)
    filter_upwards [hfin] with ω h
    have hf (j) : (N ω).restrict (observation s) (finPart (intensity d α) j) ≠ ∞ :=
      ne_top_of_le_ne_top (h j).ne (Measure.restrict_le_self _)
    dsimp only [X,K]
    rw [finitize_apply_of_ne_top _ hf,compensatedM_observed]
  apply Measurable.stronglyMeasurable
  intro B hB
  change MeasurableSet[(usualAugmentation F P) s] (X ⁻¹' B)
  unfold usualAugmentation
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr ?_
  intro j
  refine MeasurableSpace.measurableSet_iInf.mpr fun hsj => ?_
  exact ⟨(measurable_compensatedM (N := N)) hB,K ⁻¹' B,F.mono hsj.le _ (hK hB),
    he.mono fun ω h => by simp only [mem_preimage,h]⟩

/-- The compensated process itself is a martingale for the usual augmentation
of the positive-time noise on its entire finite horizon. -/
theorem compensatedM_usual_martingale (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) :
    Martingale (fun (s : Icc (0:ℝ) t) ω => compensatedM α β a b R t s (N ω))
      (usualHorizonNoise N P t) P := by
  let X := fun (s : Icc (0:ℝ) t) ω => compensatedM α β a b R t s (N ω)
  let Y := fun (s : Icc (0:ℝ) t) ω => martingaleM α β a b R t s (N ω)
  let F := noiseFiltration N t
  have hY : Martingale Y F P := martingaleM_martingale hN hα hβ ha hab hR
  have he (s : Icc (0:ℝ) t) : Y s =ᵐ[P] X s := (martingaleM_eq_compensated hN).mono fun ω h => h s
  have hi (s : Icc (0:ℝ) t) : Integrable (X s) P := (hY.integrable s).congr (he s)
  have had : StronglyAdapted (usualHorizonNoise N P t) X := usual_adapted hN
  refine ⟨had, fun i j hij => Filter.EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq ((usualHorizonNoise N P t).le i) (hi j)
    (fun _ _ _ => (hi i).integrableOn) _ (had i).aestronglyMeasurable
  intro E hE _
  rcases hij.eq_or_lt with rfl | hij
  · rfl
  obtain ⟨u,_,hmem,hu⟩ := exists_seq_strictAnti_tendsto' (show (i:ℝ) < j from hij)
  let r := fun n => (⟨u n, i.2.1.trans (hmem n).1.le,(hmem n).2.le.trans j.2.2⟩ : Icc (0:ℝ) t)
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X (r n) ω) atTop (𝓝 (X i ω)) := by
    filter_upwards [compensatedM_paths (R := R) hN hα hβ.le ha hab (i.2.1.trans i.2.2)] with ω h
    have hright := h.1.1 (i:ℝ)
    have hu' : Tendsto u atTop (𝓝[>] (i:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall fun n => (hmem n).1⟩
    have ht := hright.tendsto.comp hu'
    have heq (n) : min (u n) t = u n := min_eq_left (r n).2.2
    simpa only [X,r,min_eq_left i.2.2,heq,Function.comp_def ] using ht
  have hui : UnifIntegrable (fun n => X (r n)) 1 P := by
    have hz := (hY.integrable j).uniformIntegrable_condExp (fun n => F.le (r n))
    apply (unifIntegrable_congr_ae (fun n => (hY.condExp_ae_eq (show r n ≤ j from (hmem n).2.le)).trans (he (r n)))).mp
    exact hz.unifIntegrable
  have hLp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun n => (hi (r n)).aestronglyMeasurable) (memLp_one_iff_integrable.mpr (hi i)) hui hconv
  have hInt := tendsto_integral_of_L1' (μ := P.restrict E) (X i)
    (Eventually.of_forall fun n => (hi (r n)).integrableOn (s := E))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp
      (fun _ => zero_le) (fun n => eLpNorm_restrict_le _ 1 P E))
  have eqn (n : ℕ) : ∫ ω in E, X (r n) ω ∂P = ∫ ω in E, X j ω ∂P := by
    obtain ⟨B,hB,e⟩ := exists_raw_at_later (F := positiveNoiseFiltration N) (P := P)
      (r := (⟨r n,(r n).2.1⟩ : ℝ≥0)) (i := (⟨i,i.2.1⟩ : ℝ≥0))
      (show (i:ℝ) < r n from (hmem n).1) hE
    have hset : E =ᵐ[P] B := e
    rw [setIntegral_congr_set hset,setIntegral_congr_set (f := X j) hset]
    exact (setIntegral_congr_ae (F.le _ _ (rawPositive_le_old (r n) _ hB))
      ((he (r n)).symm.mono fun ω h _ => h)).trans
      ((hY.setIntegral_eq (show r n ≤ j from (hmem n).2.le) (rawPositive_le_old (r n) _ hB)).trans
      (integral_congr_ae (ae_restrict_of_ae (he j))))
  simp only [eqn] at hInt
  exact (tendsto_nhds_unique hInt tendsto_const_nhds)

end StablePAM.SectionFour
