import StablePAM.Moments.SmallKernelChaos
import StablePAM.Comparison.CovarianceMecke
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Centering and mark-cutoff conditional expectations of individual point-source chaoses. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
namespace StablePAM
private abbrev Pt (d : ℕ) := ℝ × (Fin d → ℝ)
private abbrev At (d : ℕ) := Atom (Fin d → ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {N : Kernel Ω (At d)} [IsSFiniteKernel N]
  {P : Measure Ω} [IsProbabilityMeasure P] {α β a a' b s : ℝ}

/-- Every positive chaos has mean zero, with no upper bound on the coupling. -/
theorem integral_smallKernelChaos_succ (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt d) :
    (∫ ω, smallKernelChaos α β a b s y (n+1) q (N ω) ∂P) = 0 := by
  rw [integral_congr_ae (ae_smallKernelChaos_succ hN β a b s y n q)]
  exact integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink (measurable_weight ..) s q (measurable_smallKernelChaosVersion ..))
    (by simp) (isPredictableFun_fieldLink _ _ _ (smallKernelChaosVersion_add_dirac α β a b s y n))
    (lintegral_smallKernelChaos_fieldLink_ne_top hN ha hβ hl hab s y n q)

/-- Duality for an actual positive-order chaos, with any bounded configuration observable. -/
theorem smallKernelChaos_succ_duality (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt d)
    {H : Measure (At d) → ℝ} (hH : Measurable H) {M : ℝ} (hM : ∀ m, |H m|≤M) :
    (∫ ω, smallKernelChaos α β a b s y (n+1) q (N ω) * H (N ω) ∂P) =
      ∫ z, (link heat (weight β a b) s q z).toReal *
        ∫ ω, smallKernelChaos α β a b s y n (z.1,z.2.1) (N ω) *
          (H (N ω+Measure.dirac z)-H (N ω)) ∂P ∂intensity d α := by
  have H' := compInt_mul_observable hN
    (measurable_fieldLink (measurable_weight β a b) s q (measurable_smallKernelChaosVersion α β a b s y n))
    (isPredictableFun_fieldLink _ _ _ (smallKernelChaosVersion_add_dirac α β a b s y n))
    (lintegral_smallKernelChaos_fieldLink_ne_top hN ha hβ hl hab s y n q) H (hH.comp N.measurable)
    (hH.comp ((N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst))) hM
  refine Eq.trans ?_ (H'.trans ?_)
  · apply integral_congr_ae
    exact (ae_smallKernelChaos_succ hN β a b s y n q).mono (fun ω e => congrArg (·*H (N ω)) e)
  · apply integral_congr_ae; apply ae_of_all; intro z
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_finitize_eq hN] with ω h
    simp only [fieldLink,smallKernelChaosVersion,h,mul_assoc]
/-- Testing by any bounded function of the retained mark band gives the same
integral at the two cutoffs, for every individual chaos order. -/
theorem integral_smallKernelChaos_mul_restrict (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (hl : 0<a') (haa : a'≤a) (hab : a≤b)
    (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt d) (H : Measure (At d) → ℝ)
    (hH : Measurable H) {M : ℝ} (hM : ∀ m, |H m|≤M) :
    (∫ ω, smallKernelChaos α β a' b s y n q (N ω) * H ((N ω).restrict (markSet (Ioc a b))) ∂P) =
    (∫ ω, smallKernelChaos α β a b s y n q (N ω) * H ((N ω).restrict (markSet (Ioc a b))) ∂P) := by
  classical
  let L : Set (At d) := markSet (Ioc a b)
  have hmL : MeasurableSet L := measurableSet_markSet measurableSet_Ioc
  induction n generalizing q H M with
  | zero => rfl
  | succ n ih =>
    let G := fun m : Measure (At d) => H (m.restrict L)
    have mG : Measurable G := hH.comp (measurable_restrict_measure hmL)
    have bG (m : Measure (At d)) : |G m|≤M := hM _
    rw [smallKernelChaos_succ_duality hN ha hβ hl (haa.trans hab) s y n q mG bG,
      smallKernelChaos_succ_duality hN ha hβ (hl.trans_le haa) hab s y n q mG bG]
    apply integral_congr_ae; apply ae_of_all; intro z
    by_cases hz : z∈L
    · let D := fun m : Measure (At d) => H (m+Measure.dirac z)-H m
      have hD : Measurable D := (hH.comp (measurable_id.add measurable_const)).sub hH
      have bD (m : Measure (At d)) : |D m|≤M+M := (abs_sub _ _).trans (add_le_add (hM _) (hM _))
      have hEq (m : Measure (At d)) : G (m+Measure.dirac z)-G m = D (m.restrict L) := by
        simp only [G,D,Measure.restrict_add,restrict_dirac' hmL,ite_eq_left hz]
      simp_rw [hEq]
      rw [ih (z.1,z.2.1) D hD bD]
      congr 2
      have hm : z.2.2∈Ioc a b := hz
      have hm' : z.2.2∈Ioc a' b := ⟨haa.trans_lt hm.1,hm.2⟩
      simp only [link,weight,indicator_of_mem hm',indicator_of_mem hm]
    · have hEq (m : Measure (At d)) : G (m+Measure.dirac z)-G m=0 := by
        simp [G,Measure.restrict_add,restrict_dirac' hmL,hz]
      simp [hEq]

/-- Each chaos depends pathwise only on the atoms in its defining mark band. -/
theorem smallKernelChaos_restrict_band (α β a b s : ℝ) (y : Fin d → ℝ) (n : ℕ)
    (q : Pt d) (m : Measure (At d)) :
    smallKernelChaos α β a b s y n q (m.restrict (markSet (Ioc a b))) =
      smallKernelChaos α β a b s y n q m := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    let L : Set (At d) := markSet (Ioc a b)
    let J := fieldLink (weight β a b) s q (smallKernelChaos α β a b s y n)
    have E : (fun z => J z (m.restrict L)) = fun z => J z m :=
      funext fun z => congrArg ((link heat (weight β a b) s q z).toReal * ·) (ih (z.1,z.2.1))
    change (∫ z, J z (m.restrict L) ∂m.restrict L)-(∫ z, J z (m.restrict L) ∂intensity d α) =
      (∫ z, J z m ∂m)-(∫ z, J z m ∂intensity d α)
    rw [E]
    congr 1
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : z.2.2∉Ioc a b := hz
    by_cases ht : s<z.1 ∧ z.1<q.1 <;> simp [J,fieldLink,link,ht,weight,hz']

theorem integrable_smallKernelChaos (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (hl : 0<a) (hab : a≤b) (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt d) :
    Integrable (fun ω => smallKernelChaos α β a b s y n q (N ω)) P := by
  refine ⟨((measurable_smallKernelChaos N α β a b s y n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  exact (smallKernelChaos_lintegral_enorm_le hN ha hβ hl hab y n q (T := q.1-s) le_rfl).trans_lt
    ((ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top).lt_top)

/-- The information in the full configuration of atoms whose marks belong to (a,b]. -/
noncomputable abbrev chaosBandSigma (N : Kernel Ω (At d)) (a b : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (N ω).restrict (markSet (Ioc a b))) inferInstance

/-- Conditioning an individual point-source chaos on the entire retained Poisson
band erases precisely the discarded marks, at every chaos order. -/
theorem condExp_smallKernelChaos_restrict (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (hl : 0<a') (haa : a'≤a) (hab : a≤b)
    (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt d) :
    P[fun ω => smallKernelChaos α β a' b s y n q (N ω) | chaosBandSigma N a b] =ᵐ[P]
      fun ω => smallKernelChaos α β a b s y n q (N ω) := by
  classical
  let L : Set (At d) := markSet (Ioc a b)
  have hL : MeasurableSet L := measurableSet_markSet measurableSet_Ioc
  let R := fun ω => (N ω).restrict L
  have mR : Measurable R := (measurable_restrict_measure hL).comp N.measurable
  have hm : chaosBandSigma N a b ≤ ‹MeasurableSpace Ω› := mR.comap_le
  let K := finitize ((intensity d α).restrict L)
  let V := fun m => smallKernelChaos α β a b s y n q (K m)
  have mV : Measurable V := (measurable_smallKernelChaos K α β a b s y n).comp
    (measurable_const.prodMk measurable_id)
  have hVR : (fun ω => V (R ω)) =ᵐ[P] fun ω => smallKernelChaos α β a b s y n q (N ω) := by
    filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hL)] with ω he
    change K (R ω)=R ω at he
    change smallKernelChaos α β a b s y n q (K (R ω))=_
    rw [he]
    exact smallKernelChaos_restrict_band α β a b s y n q (N ω)
  have hRV : Measurable[chaosBandSigma N a b] R := comap_measurable R
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_smallKernelChaos hN ha hβ hl (haa.trans hab) s y n q)
    (fun _ _ _ => (integrable_smallKernelChaos hN ha hβ (hl.trans_le haa) hab s y n q).integrableOn) _ 
    ((mV.comp hRV).stronglyMeasurable.aestronglyMeasurable.congr hVR)
  intro E hE _
  obtain ⟨H,hH,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  let T := H.indicator (fun _ => (1:ℝ))
  have hTb (m : Measure (At d)) : |T m|≤1 := by by_cases hh : m∈H <;> simp [T,hh]
  have hTest := integral_smallKernelChaos_mul_restrict hN ha hβ hl haa hab s y n q T
    (measurable_const.indicator hH) hTb
  have I (c : ℝ) : (∫ ω, smallKernelChaos α β c b s y n q (N ω) * T (R ω) ∂P) =
      ∫ ω in R ⁻¹' H, smallKernelChaos α β c b s y n q (N ω) ∂P := by
    rw [←integral_indicator (mR hH)]
    apply integral_congr_ae; apply ae_of_all; intro ω
    by_cases hh : R ω∈H <;> simp [T,Set.indicator,hh]
  exact (I a).symm.trans (hTest.symm.trans (I a'))

/-- As the lower cutoff decreases, the retained configurations form a filtration. -/
noncomputable def chaosBandFiltration (N : Kernel Ω (At d)) (l : ℕ → ℝ) (b : ℝ)
    (hl : Antitone l) : Filtration ℕ ‹MeasurableSpace Ω› where
  seq k := chaosBandSigma N (l k) b
  mono' i j hij := by
    let L := fun k : ℕ => (markSet (Ioc (l k) b) : Set (At d))
    have hL (k) : MeasurableSet (L k) := measurableSet_markSet measurableSet_Ioc
    have hsub : L i ⊆ L j := fun z hz => ⟨(hl hij).trans_lt hz.1,hz.2⟩
    let R := fun (k : ℕ) ω => (N ω).restrict (L k)
    have hR : R i = (fun m : Measure (At d) => m.restrict (L i)) ∘ R j :=
      funext fun _ => (Measure.restrict_restrict_of_subset hsub).symm
    change MeasurableSpace.comap (R i) _ ≤ MeasurableSpace.comap (R j) _
    rw [hR,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrict_measure (hL i)).comap_le
  le' k := ((measurable_restrict_measure (measurableSet_markSet (measurableSet_Ioc (a := l k) (b := b)))).comp
    N.measurable).comap_le

/-- For any decreasing sequence of positive lower cutoffs each chaos order has
a martingale version for the full retained-noise filtration. -/
theorem exists_martingale_smallKernelChaos (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (hβ : 0≤β) (l : ℕ → ℝ) (hl : Antitone l) (hpos : ∀ i, 0<l i) (hb : ∀ i, l i≤b)
    (s : ℝ) (y : Fin d → ℝ) (n : ℕ) (q : Pt d) :
    ∃ M : ℕ → Ω → ℝ, Martingale M (chaosBandFiltration N l b hl) P ∧
      ∀ᵐ ω ∂P, ∀ i, M i ω = smallKernelChaos α β (l i) b s y n q (N ω) := by
  let F := chaosBandFiltration N l b hl
  let X := fun (k : ℕ) ω => smallKernelChaos α β (l k) b s y n q (N ω)
  let M := fun k => P[X k | F k]
  have hM (k) : M k =ᵐ[P] X k :=
    condExp_smallKernelChaos_restrict hN ha hβ (hpos k) le_rfl (hb k) s y n q
  refine ⟨M,⟨fun _ => stronglyMeasurable_condExp, fun i j hij => ?_⟩, ae_all_iff.mpr hM⟩
  exact (condExp_congr_ae (hM j)).trans ((condExp_smallKernelChaos_restrict hN ha hβ
    (hpos j) (hl hij) (hb i) s y n q).trans (hM i).symm)

end StablePAM
