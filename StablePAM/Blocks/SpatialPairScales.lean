import StablePAM.Blocks.SpatialBlockScales
import StablePAM.Blocks.PairsOfMarks
import StablePAM.Comparison.ComparisonRateScales

/-! Scaling of the two-large-mark probability on the growing spatial grid. -/
open Real Filter
open scoped Topology
namespace StablePAM
open SectionFour

noncomputable def spatialPairScale (d : ℕ) (α β R : ℝ) := β*R^((d:ℝ)/α)

noncomputable def spatialRawPairProbability (d : ℕ) (α β t R σ : ℝ) :=
  (exp (-t/6)*(t/12)^2*α^2)*β^(2*α)*pairMarkIntegral α (spatialPairScale d α β R) σ

theorem spatialPairScale_power {d : ℕ} {α β R : ℝ} (ha : 0<α) (hb : 0<β) (hR : 0<R) :
    β^(2*α)*(spatialPairScale d α β R)^(-α) = β^α/R^d := by
  rw [spatialPairScale,Real.mul_rpow hb.le (Real.rpow_nonneg hR.le _),←Real.rpow_mul hR.le,
    show (d:ℝ)/α*(-α)=-(d:ℝ) by field_simp,Real.rpow_neg hR.le,Real.rpow_natCast,←mul_assoc,←Real.rpow_add hb]
  rw [show 2*α+ -α=α by ring,div_eq_mul_inv]

theorem spatialPairScale_bounds {ι : Type*} {l : Filter ι} {d : ℕ} {α B : ℝ} {R β : ι → ℝ}
    (hd : 0<d) (ha : 0<α) (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : ∀ᶠ n in l, 1≤comparisonRate α (β n) (R n)) :
    ∀ᶠ n in l, (R n)^((d:ℝ)/(2*α)) ≤ spatialPairScale d α (β n) (R n) ∧
      spatialPairScale d α (β n) (R n) ≤ (R n)^(2*d/α) := by
  let e := (d:ℝ)/(2*α)
  have he : 0<e := by dsimp [e]; positivity
  have h₁ := hR.eventually (isLittleO_log_rpow_rpow_atTop (1/α) he).eventuallyLE
  have h₂ := (tendsto_rpow_atTop (div_pos (Nat.cast_pos.mpr hd) ha)).comp hR
  filter_upwards [hR.eventually_gt_atTop 1,hβ,hbudget,h₁,h₂.eventually_ge_atTop B] with n hr hb hbu hlog hB
  have h0 := zero_lt_one.trans hr
  have hl0 := log_pos hr
  have hlow := inv_coupling_le_log ha hb.1 hr hbu
  have hlow' : (β n)⁻¹ ≤ (R n)^e := hlow.trans (by simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hl0.le _),abs_of_nonneg (rpow_nonneg h0.le _)] using hlog)
  have hq := (inv_le_iff_one_le_mul₀ hb.1).mp hlow'
  constructor
  · change (R n)^e ≤ β n*(R n)^((d:ℝ)/α)
    rw [show (d:ℝ)/α=e+e by dsimp [e]; ring,Real.rpow_add h0]
    nlinarith only [mul_le_mul_of_nonneg_left hq (rpow_nonneg h0.le e)]
  · change β n*(R n)^((d:ℝ)/α) ≤ _
    rw [show 2*(d:ℝ)/α=d/α+d/α by ring,Real.rpow_add h0]
    exact mul_le_mul_of_nonneg_right (hb.2.trans hB) (rpow_nonneg h0.le _)

theorem spatialPairScale_tendsto {ι : Type*} {l : Filter ι} {d : ℕ} {α B : ℝ} {R β : ι → ℝ}
    (hd : 0<d) (ha : 0<α) (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : ∀ᶠ n in l, 1≤comparisonRate α (β n) (R n)) :
    Tendsto (fun n => spatialPairScale d α (β n) (R n)) l atTop :=
  tendsto_atTop_mono' l ((spatialPairScale_bounds hd ha hR hβ hbudget).mono fun _ h => h.1)
    ((tendsto_rpow_atTop (div_pos (Nat.cast_pos.mpr hd) (by positivity : 0<2*α))).comp hR)

theorem spatialPairScale_threshold {ι : Type*} {l : Filter ι} {d : ℕ} {α φ : ℝ} {R β : ι → ℝ}
    (hd : 0<d) (ha : 0<α) (hφ : φ<1/α) (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n)
    (hbudget : ∀ᶠ n in l, 1≤comparisonRate α (β n) (R n)) :
    Tendsto (fun n => ((R n)^φ)^d/spatialPairScale d α (β n) (R n)) l (𝓝 0) := by
  have hne : φ*d-(d:ℝ)/α<0 := by
    have h := mul_lt_mul_of_pos_right hφ (Nat.cast_pos.mpr hd : 0<(d:ℝ)); linarith only [h,show 1/α*(d:ℝ)=d/α by ring]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_rpow_mul_log_rpow hne (1/α)).comp hR)
  · filter_upwards [hR.eventually_gt_atTop 1,hβ] with n h h'; dsimp [spatialPairScale]; positivity
  · filter_upwards [hR.eventually_gt_atTop 1,hβ,hbudget] with n h h' hb
    have hr := zero_lt_one.trans h
    have HH := mul_le_mul_of_nonneg_left (inv_coupling_le_log ha h' h hb) (Real.rpow_nonneg hr.le (φ*d-d/α))
    dsimp [Function.comp_def]; apply le_trans _ HH
    rw [Real.rpow_sub hr, Real.rpow_mul hr.le,Real.rpow_natCast,spatialPairScale]; apply le_of_eq; ring

set_option maxHeartbeats 600000 in
/-- Uniform lower and upper bounds for the probability of the raw two-mark pattern. -/
theorem spatialRawPairProbability_bounds {ι : Type*} {l : Filter ι} {d : ℕ} {α t B σ : ℝ} {R β : ι → ℝ}
    (hd : 0<d) (ha : 0<α) (ht : 0<t) (hσ : 1≤σ) (hR : Tendsto R l atTop) (hβ : ∀ᶠ n in l, 0<β n ∧ β n≤B)
    (hbudget : ∀ᶠ n in l, 1≤comparisonRate α (β n) (R n)) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n in l,
      c*comparisonRate α (β n) (R n)/(R n)^d ≤ spatialRawPairProbability d α (β n) t (R n) σ ∧
      spatialRawPairProbability d α (β n) t (R n) σ ≤ C*log (R n)/(R n)^d := by
  let A n := spatialPairScale d α (β n) (R n)
  let k := exp (-t/6)*(t/12)^2*α^2
  let c := k*(1/α)*σ^(-α)/4*((d:ℝ)/(2*α))
  let C := k*(1/(2*α))*σ^(-α)*(max 1 B)^α*(2*d/α)
  have hs := zero_lt_one.trans_le hσ
  have hk : 0<k := by dsimp [k]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hA := spatialPairScale_tendsto hd ha hR hβ hbudget
  have hal := tendsto_log_atTop.comp hA
  have hah := (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp hA
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hβ,hR.eventually_gt_atTop 1,spatialPairScale_bounds hd ha hR hβ hbudget,
    hA.eventually_gt_atTop 1,hal.eventually_ge_atTop (4*(log σ+1/α)),hah.eventually_ge_atTop σ] with n hb hR' hsA hA1 hlog hσA
  have hr := zero_lt_one.trans hR'
  have ha0 : 0<A n := zero_lt_one.trans hA1
  have hl : 0≤log (R n) := (log_pos hR').le
  have hg₁ : (d:ℝ)/(2*α)*log (R n) ≤ log (A n) := by
    simpa only [Real.log_rpow hr] using (Real.log_le_log (rpow_pos_of_pos hr _) hsA.1)
  have hg₂ : log (A n) ≤ (2*(d:ℝ)/α)*log (R n) := by
    simpa only [Real.log_rpow hr] using (Real.log_le_log ha0 hsA.2)
  have hsmall : log (A n)/4 ≤ 1/2*log (A n)-log σ-1/α := by change 4*(log σ+1/α) ≤ log (A n) at hlog; linarith
  have HH := spatialPairScale_power (d := d) ha hb.1 hr
  change (β n)^(2*α)*(A n)^(-α) = (β n)^α/(R n)^d at HH
  have hbp := hb.1
  have hAl := (log_pos hA1).le
  have hn : 0≤k*(β n)^(2*α) := by positivity
  have hsmall' := (mul_le_mul_of_nonneg_left hsmall (show 0≤1/α*σ^(-α)*(A n)^(-α) by positivity)).trans (pairMarkIntegral_lower ha hA1 hσ hσA)
  have hbig := pairMarkIntegral_upper ha hA1 hs
  have hβB := rpow_le_rpow hb.1.le (hb.2.trans (le_max_right 1 B)) ha.le
  change _ ≤ k*(β n)^(2*α)*pairMarkIntegral α (A n) σ ∧ k*(β n)^(2*α)*pairMarkIntegral α (A n) σ ≤ _
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hsmall' hn)
    change c*((β n)^α*log (R n))/(R n)^d ≤ _
    calc
      _ = (k*(1/α)*σ^(-α)/4*((β n)^α/(R n)^d))*((d:ℝ)/(2*α)*log (R n)) := by dsimp only [c]; ring
      _ ≤ (k*(1/α)*σ^(-α)/4*((β n)^α/(R n)^d))*log (A n) := mul_le_mul_of_nonneg_left hg₁ (by positivity)
      _ = _ := by rw [←HH]; ring
  · apply (mul_le_mul_of_nonneg_left hbig hn).trans
    calc
      _ = (k*(1/(2*α))*σ^(-α))*((β n)^α/(R n)^d)*log (A n) := by rw [←HH]; ring
      _ ≤ (k*(1/(2*α))*σ^(-α))*((max 1 B)^α/(R n)^d)*((2*d/α)*log (R n)) := by
        apply mul_le_mul _ hg₂ hAl (by positivity)
        apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hβB (pow_nonneg hr.le d)) (by positivity)
      _ = _ := by dsimp only [C]; ring
end StablePAM
