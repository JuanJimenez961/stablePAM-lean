import StablePAM.Blocks.SpatialBlockReduction
import StablePAM.Blocks.IndependentArrayTails

/-! Infinitesimality and the tightness obstruction for the true independent block laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace StablePAM
open SectionFour WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t R b L : ℝ}

theorem integrable_spatialBlockMass (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t)
    (i : Fin d → ℤ) : Integrable (spatialBlockMass N α β t R b L i) P := by
  have hprod := ((spatial_field_integrable hN ha ha2 hd hβ ht R).sub
    (integrable_const (1 : ℝ))).const_mul (R^(-(d:ℝ)/α)/β)
  exact (hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume
    (show spatialBlockWindow d R ∩ spatialBlockCore b L i ⊆ spatialBlockWindow d R from inter_subset_left)) le_rfl)).integral_prod_right

/-- The first-moment estimate for a single clipped block, uniform in its position. -/
theorem integral_abs_spatialBlockMass_le (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0<β) (ht : 0<t)
    (hR : 0<R) (hb : 0<b) (hL : 0≤L) (i : Fin d → ℤ) :
    (∫ ω, |spatialBlockMass N α β t R b L i ω| ∂P) ≤ 2*(R^(-(d:ℝ)/α)/β)*b^d := by
  let E := spatialBlockWindow d R ∩ spatialBlockCore b L i
  let k := R^(-(d:ℝ)/α)/β
  let F (x : Fin d → ℝ) (ω : Ω) := k*(uStar α β (N ω) (t,x)-1)
  let X := spatialBlockMass N α β t R b L i
  have hk : 0≤k := by dsimp [k]; positivity
  have hprod₀ := spatial_field_integrable hN ha ha2 hd hβ.le ht.le R
  have hprod : Integrable (Function.uncurry F) ((volume.restrict E).prod P) :=
    ((hprod₀.sub (integrable_const _)).const_mul k).mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume (show E ⊆ spatialBlockWindow d R from inter_subset_left)) le_rfl)
  have hpt (x) : (∫ ω, |F x ω| ∂P) ≤ k*2 := by
    have hu := ae_uStar_eq hN ha hβ.le (q := (t,x)) ht.le
    have hs := (tendsto_cutoffSolTop hN ha ha2 hd hβ.le (t,x) ht.le).2
    have hi : Integrable (fun ω => uStar α β (N ω) (t,x)) P := hs.1.congr (hu.mono fun _ h => h.symm)
    have hm := (integral_congr_ae hu).trans hs.2.2
    simp only [F,abs_mul,abs_of_nonneg hk,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (centered_field_L1 hi (fun _ => uStar_nonneg ..) hm.le) hk
  have hiX : Integrable X P := hprod.integral_prod_right
  have hE : volume E≠∞ := (isCompact_Icc.isBounded.subset (show E ⊆ spatialBlockWindow d R from inter_subset_left)).measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hE
  have hv : volume.real E ≤ b^d := (measureReal_mono (inter_subset_right.trans (spatialBlockCore_subset_cell b hL i))
    (by simp [volume_spatialGridCell hb])).trans_eq (by simp [Measure.real,volume_spatialGridCell hb,ENNReal.toReal_ofReal (pow_nonneg hb.le d)])
  calc
    _ ≤ ∫ ω, (∫ x in E, |F x ω|) ∂P := integral_mono hiX.abs hprod.abs.integral_prod_right (fun _ => abs_integral_le_integral_abs)
    _ = ∫ x in E, ∫ ω, |F x ω| ∂P := (integral_integral_swap (f := fun x ω => |F x ω|) hprod.abs).symm
    _ ≤ ∫ _x in E, k*2 := integral_mono hprod.abs.integral_prod_left (integrable_const _) hpt
    _ ≤ 2*k*b^d := by rw [setIntegral_const,smul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left hv hk]

theorem spatialBlockMass_tail_le (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0<β) (ht : 0<t)
    (hR : 0<R) (hb : 0<b) (hL : 0≤L) (i : Fin d → ℤ) {r : ℝ} (hr : 0<r) :
    P.real {ω | r < |spatialBlockMass N α β t R b L i ω|} ≤ 2*(R^(-(d:ℝ)/α)/β)*b^d/r := by
  let X := spatialBlockMass N α β t R b L i
  have hX := measurable_spatialBlockMass (N := N) (α := α) (β := β) (t := t) (R := R) (b := b) (L := L) i
  have hiX : Integrable X P := integrable_spatialBlockMass hN ha ha2 hd hβ.le ht.le i
  have hmean := integral_abs_spatialBlockMass_le hN ha ha2 hd hβ ht hR hb hL i
  let D := {ω | r < |X ω|}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have htail : r*P.real D ≤ ∫ ω, |X ω| ∂P := by
    calc
      _ = ∫ ω, D.indicator (fun _ => r) ω ∂P := by rw [integral_indicator hD,setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ _ := integral_mono ((integrable_const r).indicator hD) hiX.abs (fun ω => by
        by_cases h : ω∈D
        · simpa [h] using (show r ≤ |X ω| from le_of_lt h)
        · simpa [h] using abs_nonneg (X ω))
  exact (le_div_iff₀ hr).mpr (by simpa [mul_comm r] using htail.trans hmean)

theorem spatialBlockMass_infinitesimal {ι : Type*} {l : Filter ι} {φ : ℝ} {R β : ι → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hφ : φ<1/α) (hR : Tendsto R l atTop)
    (hβ : ∀ᶠ i in l, 0<β i) (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i)) {r ε : ℝ} (hr : 0<r) (hε : 0<ε) :
    ∀ᶠ n in l, ∀ i : Fin d → ℤ, P.real {ω | r < |spatialBlockMass N α (β n) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) i ω|} ≤ ε := by
  have ha0 := zero_lt_one.trans ha
  have hneg : -(d:ℝ)/α+φ*d<0 := by
    have h := mul_lt_mul_of_pos_right hφ (Nat.cast_pos.mpr hdim : 0<(d:ℝ))
    linarith only [h,show (1/α)*(d:ℝ)=d/α by ring,show -(d:ℝ)/α=-(d/α) by ring]
  have hlim := ((tendsto_rpow_mul_log_rpow hneg (1/α)).const_mul (2/r)).comp hR
  filter_upwards [hβ,hbudget,hR.eventually_gt_atTop 1,hlim.eventually (gt_mem_nhds (by simpa using hε : 2/r*0<ε))] with n hb hrate hR' hh i
  have hr0 := zero_lt_one.trans hR'
  have hle := spatialBlockMass_tail_le (L := spatialBlockRadius d t (R n)) hN ha ha2 hd hb ht hr0 (Real.rpow_pos_of_pos hr0 φ) (Real.sqrt_nonneg _) i hr
  apply hle.trans (le_trans ?_ hh.le)
  have h1 := inv_coupling_le_log ha0 hb hR' hrate
  change 2*((R n)^(-(d:ℝ)/α)/β n)*((R n)^φ)^d/r ≤ 2/r*((R n)^(-(d:ℝ)/α+φ*d)*(Real.log (R n))^(1/α))
  rw [Real.rpow_add hr0,Real.rpow_mul hr0.le,Real.rpow_natCast,div_eq_mul_inv _ (β n)]
  convert mul_le_mul_of_nonneg_left h1 (show 0≤2*(R n)^(-(d:ℝ)/α)*((R n)^φ)^d/r by positivity) using 1 <;> ring

end StablePAM
