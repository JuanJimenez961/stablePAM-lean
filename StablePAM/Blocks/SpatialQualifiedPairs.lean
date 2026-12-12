import StablePAM.Blocks.SpatialPairDivergence
import StablePAM.Blocks.SpatialCriticalCriterion
import StablePAM.Blocks.RawPairEvent

/-! Joins the exact raw-cell probabilities to the comparison for the normalized full field. -/
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
namespace StablePAM
open SectionFour WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t A R σ L b z : ℝ}

noncomputable def spatialRawPairEvent (N : Kernel Ω (Atom (Fin d → ℝ))) (t β A σ : ℝ) (c : Fin d → ℤ) : Set Ω :=
  N ⁻¹' rawPairConfig (pairAtomWindow (firstPairTimes t) c) (pairAtomWindow (secondPairTimes t) c) β A σ

lemma measurableSet_spatialRawPairEvent (c : Fin d → ℤ) : MeasurableSet (spatialRawPairEvent N t β A σ c) :=
  N.measurable (measurableSet_rawPairConfig (measurableSet_pairAtomWindow measurableSet_Ico _) (measurableSet_pairAtomWindow measurableSet_Ico _) ..)

theorem indepSet_rawPair (hN : SatisfiesMecke N P (intensity d α)) {i j : Fin d → ℤ} (hij : i≠j) :
    IndepSet (spatialRawPairEvent N t β A σ i) (spatialRawPairEvent N t β A σ j) P := by
  let S (i : Fin d → ℤ) := spatialAtomSet (spatialGridCell 1 i)
  let V (i : Fin d → ℤ) (ω : Ω) := (N ω).restrict (S i)
  let D (i : Fin d → ℤ) := rawPairConfig (pairAtomWindow (firstPairTimes t) i) (pairAtomWindow (secondPairTimes t) i) β A σ
  have hs (i : Fin d → ℤ) : MeasurableSet (S i) := measurableSet_spatialAtomSet (measurableSet_spatialGridCell 1 i)
  have hm (i : Fin d → ℤ) : Measurable (V i) := (measurable_restrict_measure (hs i)).comp N.measurable
  have hind := iIndepFun_restrict_noise hN S hs (fun i j hij => by
    rw [show S i ∩ S j=∅ from disjoint_iff_inter_eq_empty.mp ((@pairwiseDisjoint_spatialGridCell d 1 zero_lt_one i j hij).preimage _),measure_empty])
  have hD (i : Fin d → ℤ) : MeasurableSet (D i) := measurableSet_rawPairConfig
    (measurableSet_pairAtomWindow measurableSet_Ico i) (measurableSet_pairAtomWindow measurableSet_Ico i) ..
  have he (i : Fin d → ℤ) : spatialRawPairEvent N t β A σ i = V i ⁻¹' D i := by
    let E := pairAtomWindow (firstPairTimes t) i
    let F := pairAtomWindow (secondPairTimes t) i
    have hE : MeasurableSet E := measurableSet_pairAtomWindow measurableSet_Ico i
    have hF : MeasurableSet F := measurableSet_pairAtomWindow measurableSet_Ico i
    have he : E⊆S i := fun _ h => h.2.1
    have hf : F⊆S i := fun _ h => h.2.1
    ext ω
    change (N ω ∈ rawPairConfig E F β A σ) ↔ (N ω).restrict (S i) ∈ rawPairConfig E F β A σ
    simp only [rawPairConfig,mem_setOf_eq,Measure.restrict_apply hE,Measure.restrict_apply hF,inter_eq_left.mpr he,
      inter_eq_left.mpr hf,Measure.restrict_restrict_of_subset he,Measure.restrict_restrict_of_subset hf]
  rw [he,he]
  exact (indepFun_iff_indepSet_preimage (hm i) (hm j)).mp (hind.indepFun hij) _ _ (hD i) (hD j)

theorem spatialBlockMass_of_large_integral (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hβ : 0<β)
    (hR : 0<R) (hb : 0<b) (hL : 0≤L) {k : Fin d → ℤ} (hk : k∈spatialFullBlocks d R b) :
    ∀ᵐ ω ∂P, spatialPairScale d α β R*z+b^d < ∫ x in spatialBlockCore b L k, uStar α β (N ω) (t,x) →
      z<spatialBlockMass N α β t R b L k ω := by
  let E := spatialBlockCore b L k
  have hsub := (spatialBlockCore_subset_cell b hL k).trans (spatialGridCell_subset_window_of_full hb hk)
  have hi := (spatial_field_integrable hN ha ha2 hd hβ.le ht.le R).prod_left_ae
  have hvol : volume.real E ≤ b^d := (measureReal_mono (spatialBlockCore_subset_cell b hL k)
    (by simp [volume_spatialGridCell hb])).trans_eq (by simp [Measure.real,volume_spatialGridCell hb,ENNReal.toReal_ofReal (pow_nonneg hb.le d)])
  have hA : 0<spatialPairScale d α β R := mul_pos hβ (rpow_pos_of_pos hR _)
  have he : R^(-(d:ℝ)/α)/β=(spatialPairScale d α β R)⁻¹ := by rw [neg_div,Real.rpow_neg hR.le,spatialPairScale]; ring
  filter_upwards [hi] with ω hω H
  have hω' : IntegrableOn (fun x => uStar α β (N ω) (t,x)) (spatialBlockWindow d R) := hω
  have hE : volume E≠∞ := (isCompact_Icc.isBounded.subset hsub).measure_lt_top.ne
  unfold spatialBlockMass
  rw [inter_eq_right.mpr hsub,integral_const_mul,he,integral_sub (hω'.mono_set hsub) (integrableOn_const (C := (1:ℝ)) hE),setIntegral_const,smul_eq_mul,mul_one,←div_eq_inv_mul]
  apply (lt_div_iff₀ hA).mpr
  change spatialPairScale d α β R*z+b^d < ∫ x in E, uStar α β (N ω) (t,x) at H
  linarith only [H,hvol,show z*spatialPairScale d α β R = spatialPairScale d α β R*z by ring]

/-- Local two-atom domination for one cell, prior to normalizing the integral. -/
def SpatialQualifiedCell (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β t A b L σ h θ : ℝ) (k c : Fin d → ℤ) : Prop :=
  ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ spatialRawPairEvent N t β A σ c ∧
    θ*P.real (spatialRawPairEvent N t β A σ c) ≤ P.real G ∧
    ∀ᵐ ω ∂P, ω∈G → σ*A*h ≤ ∫ x in spatialBlockCore b L k, uStar α β (N ω) (t,x)

/-- Uniform one-cell lower bounds imply divergent aggregate tails. The numerical choices,
raw-cell probability, independence, field normalization and counting are discharged. -/
theorem tendsto_spatialBlockTails_of_qualifiedCells {ι : Type*} {l : Filter ι} {R β : ι → ℝ}
    {B h θ φ : ℝ} (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hh : 0<h) (hθ : 0<θ) (hφ : 0<φ) (hφ' : φ<1/α)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : Tendsto (fun n => comparisonRate α (β n) (R n)) l atTop) (z : ℝ)
    (hcell : ∀ᶠ n in l, ∀ k∈spatialFullBlocks d (R n) ((R n)^φ),
      ∀ c∈spatialUnitCells ((R n)^φ) (spatialBlockRadius d t (R n)) k,
        SpatialQualifiedCell N P α (β n) t (spatialPairScale d α (β n) (R n)) ((R n)^φ) (spatialBlockRadius d t (R n))
          (max 1 ((z+2)/h)) h θ k c) :
    Tendsto (fun n => ∑ k∈spatialBlockIndices d (R n) ((R n)^φ),
      P.real {ω | z<spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) k ω}) l atTop := by
  classical
  let σ := max 1 ((z+2)/h)
  have hσ : 1≤σ := le_max_left .. 
  have hσz : z+2≤σ*h := (div_le_iff₀ hh).mp (le_max_right ..)
  have ha0 := zero_lt_one.trans ha
  have hφ1 := hφ'.trans ((div_lt_one ha0).mpr ha)
  have hrate := hbudget.eventually_ge_atTop 1
  have hA := spatialPairScale_tendsto hdim ha0 hR hβ hrate
  have hq := spatialPairScale_threshold hdim ha0 hφ' hR (hβ.mono fun _ h => h.1) hrate
  obtain ⟨c₀,C,hc,_,hp⟩ := spatialRawPairProbability_bounds hdim ha0 ht hσ hR hβ hrate
  apply tendsto_spatialBlockTails_of_cell_events hdim ha0 ht hσ hθ hφ hφ1 hR hβ hbudget
  filter_upwards [hcell,hA.eventually_gt_atTop 1,hR.eventually_gt_atTop 1,hβ,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp hA).eventually_ge_atTop B,
    hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hp,hrate] with n hcell hA1 hR' hb hAβ hq1 hpn hRate k hk
  let a := spatialPairScale d α (β n) (R n)
  let b := (R n)^φ
  let L := spatialBlockRadius d t (R n)
  let cells := spatialUnitCells b L k
  let W := spatialBlockMass N α (β n) t (R n) b L k
  let raw := spatialRawPairEvent N t (β n) a σ
  let p := spatialRawPairProbability d α (β n) t (R n) σ
  have ha' : 0<a := zero_lt_one.trans hA1
  have hR0 := zero_lt_one.trans hR'
  have hL : 0≤L := sqrt_nonneg _
  have hforce : ∀ᵐ ω ∂P, a*z+b^d < ∫ x in spatialBlockCore b L k, uStar α (β n) (N ω) (t,x) → z<W ω :=
    spatialBlockMass_of_large_integral hN ha ha2 hd ht hb.1 hR0 (rpow_pos_of_pos hR0 φ) hL hk
  have hbuf : a*z+b^d < σ*a*h := by
    have H : b^d<a := by have := (div_lt_iff₀ ha').mp hq1; simpa only [one_mul] using this
    nlinarith only [H,ha',mul_le_mul_of_nonneg_right hσz ha'.le]
  have hraw (c : Fin d → ℤ) : P.real (raw c)=p := by
    have H := probability_rawPair (σ := σ) hN ha0 hb.1 hA1 (hb.2.trans hAβ) ht c
    have hp0 : 0≤p := (show 0≤c₀*comparisonRate α (β n) (R n)/(R n)^d by
      have hrate₀ := zero_le_one.trans hRate; positivity).trans hpn.1
    exact (congrArg ENNReal.toReal H).trans (ENNReal.toReal_ofReal hp0)
  let G c := raw c ∩ {ω | z < W ω}
  have hmW : Measurable W := measurable_spatialBlockMass (N := N) (α := α) (β := β n) (t := t) (R := R n) (b := b) (L := L) k
  refine ⟨G,raw,fun c _ => (measurableSet_spatialRawPairEvent c).inter (measurableSet_lt measurable_const hmW),
    fun _ _ => inter_subset_left,fun _ _ _ _ hij => indepSet_rawPair hN hij,fun _ _ => ae_of_all _ (fun _ h => h.2),
    ?_,fun c _ => (hraw c).le⟩
  intro c hc
  obtain ⟨g,_,hsub,hlo,hfor⟩ := hcell k hk c hc
  change θ*p ≤ P.real (G c)
  rw [←hraw c]
  apply hlo.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hfor,hforce] with ω h₁ h₂ hg
  exact ⟨hsub hg,h₂ (hbuf.trans_le (h₁ hg))⟩

lemma spatialPair_retained_eventually {d : ℕ} {t : ℝ} (hd : 0<d) (ht : 0<t) :
    ∀ᶠ R : ℝ in atTop, (3:ℝ)/4≤1-2*d*exp (-(spatialBlockRadius d t R)^2/(2*t)) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop (Nat.cast_pos.mpr hd : 0<(d:ℝ))).eventually_ge_atTop (8*(d:ℝ))] with R hR h
  have hr := zero_lt_one.trans hR
  have hp : 0<R^d := pow_pos hr d
  rw [Real.rpow_natCast] at h
  have he : exp (-(spatialBlockRadius d t R)^2/(2*t)) = (R^d)⁻¹ := by
    rw [show (R^d)⁻¹=R^(-(d:ℝ)) by rw [Real.rpow_neg hr.le,Real.rpow_natCast],Real.rpow_def_of_pos hr]; congr 1
    unfold spatialBlockRadius
    rw [sq_sqrt (by have := log_pos hR; positivity)]; field_simp
  rw [he]
  have H := (div_le_iff₀ hp).mpr (show 2*(d:ℝ) ≤ 1/4*R^d by linarith only [h])
  linarith only [H,show 2*(d:ℝ)*(R^d)⁻¹=2*d/R^d by ring]

/-- The main weak limit equivalence follows from a uniform qualified-cell estimate.
All grid, tail, normalization and stable-law inputs have been proved in the model. -/
theorem fullWindowLaw_weak_iff_of_qualifiedCells {B h θ : ℝ} {β : ℝ → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hβ : ∀ᶠ R in atTop, 0<β R ∧ β R≤B)
    (hh : 0<h) (hθ : 0<θ)
    (hcell : ∀ {β' A b L σ : ℝ} {k c : Fin d → ℤ}, 0<β' → β'≤B → 0<b → 0≤L →
      (3:ℝ)/4≤1-2*d*exp (-(L^2)/(2*t)) → c∈spatialUnitCells b L k →
      1<A → 1≤σ → β'≤A^(1/4:ℝ) → SpatialQualifiedCell N P α β' t A b L σ h θ k c) :
    Tendsto (fun R => fullWindowProbabilityLaw N P α (β R) R t) atTop
      (𝓝 (sharpBoxProbabilityLaw d α t (standardStableLaw α ha ha2))) ↔
    Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0) := by
  apply fullWindowLaw_weak_iff_of_spatialBlockTails hN hdim ha ha2 hd ht hβ
  intro q φ hq _ hqa hφ hφ' R hR hbudget z _
  have ha0 := zero_lt_one.trans ha
  have hφ0 := (mul_pos (Nat.cast_pos.mpr hdim) (sub_pos.mpr ((div_lt_one ha0).mpr hqa))).trans hφ
  have hb := hR.eventually hβ
  have hA := spatialPairScale_tendsto hdim ha0 hR hb (hbudget.eventually_ge_atTop 1)
  apply tendsto_spatialBlockTails_of_qualifiedCells hN hdim ha ha2 hd ht hh hθ hφ0 hφ' hR hb hbudget z
  filter_upwards [hR.eventually_gt_atTop 1,hb,hR.eventually (spatialPair_retained_eventually hdim ht),hA.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp hA).eventually_ge_atTop B] with n hR' hb' hret hA' hmin k _ c hc
  exact hcell hb'.1 hb'.2 (rpow_pos_of_pos (zero_lt_one.trans hR') _) (sqrt_nonneg _) hret hc hA' (le_max_left ..) (hb'.2.trans hmin)

end StablePAM
