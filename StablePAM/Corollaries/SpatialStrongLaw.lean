import StablePAM.Corollaries.SpatialMean
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Almost sure and L¹ convergence of full spatial means from the quantitative spatial estimate. -/
open MeasureTheory ProbabilityTheory Filter Set ENNReal
open scoped Topology
namespace StablePAM

private theorem radial_mean_interpolate {d : ℕ} {H : ℝ → ℝ} (hH : Monotone H)
    (hpos : ∀ R>0, 0≤H R) {c : ℕ → ℝ} (hc : ∀ j,1<c j) (hc1 : Tendsto c atTop (𝓝 1))
    (hgrid : ∀ j, Tendsto (fun n : ℕ => H (c j^n)/(2*c j^n)^d) atTop (𝓝 1)) :
    Tendsto (fun R => H R/(2*R)^d) atTop (𝓝 1) := by
  let avg := fun R => H R/(2*R)^d
  have near (j : ℕ) (n₀ : ℕ) : ∀ᶠ R : ℝ in atTop, ∃ n≥n₀,
      avg (c j^n)/(c j)^d ≤ avg R ∧ avg R ≤ (c j)^d*avg (c j^(n+1)) := by
    let k := c j
    have hk : 1<k := hc j
    have hk0 := zero_lt_one.trans hk
    filter_upwards [eventually_ge_atTop (k^n₀)] with R hr
    have hr1 := (one_le_pow₀ hk.le).trans hr
    have hrp := zero_lt_one.trans_le hr1
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hr1 hk
    have hindex : n₀≤n := by
      by_contra! hh
      have h := pow_le_pow_right₀ hk.le (Nat.succ_le_of_lt hh)
      exact (hn'.trans_le (h.trans hr)).false
    have hnp := pow_pos hk0 n
    have hsp := pow_pos hk0 (n+1)
    have lower := div_le_div₀ (hpos _ hrp) (hH hn)
      (pow_pos (mul_pos (by norm_num : (0:ℝ)<2) hrp) d)
      (pow_le_pow_left₀ (by positivity : 0≤2*R) (by linarith only [hn'.le] : 2*R≤2*k^(n+1)) d)
    have upper := div_le_div₀ (hpos _ hsp) (hH hn'.le)
      (pow_pos (mul_pos (by norm_num : (0:ℝ)<2) hnp) d)
      (pow_le_pow_left₀ (by positivity : 0≤2*k^n) (by linarith only [hn] : 2*k^n≤2*R) d)
    refine ⟨n,hindex,?_,?_⟩
    · change H (k^n)/(2*k^n)^d/k^d ≤ _
      rw [div_div,← mul_pow,show 2*k^n*k=2*k^(n+1) by rw [pow_succ]; ring]
      exact lower
    · apply upper.trans_eq
      change H (k^(n+1))/(2*k^n)^d = k^d*(H (k^(n+1))/(2*k^(n+1))^d)
      rw [show (2*k^(n+1))^d = (2*k^n)^d*k^d by rw [← mul_pow,pow_succ]; ring]
      field_simp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have Hc : Tendsto (fun j => a*c j^d) atTop (𝓝 a) := by simpa using (hc1.pow d).const_mul a
    obtain ⟨j,hj⟩ := (Hc.eventually_lt_const ha).exists
    obtain ⟨n₀,hn⟩ := eventually_atTop.mp ((hgrid j).eventually (lt_mem_nhds hj))
    filter_upwards [near j n₀] with R h
    obtain ⟨n,hi,hlo,_⟩ := h
    exact ((lt_div_iff₀ (pow_pos (zero_lt_one.trans (hc j)) d)).mpr (hn n hi)).trans_le hlo
  · intro b hb
    have Hc : Tendsto (fun j => c j^d) atTop (𝓝 1) := by simpa using hc1.pow d
    obtain ⟨j,hj⟩ := (Hc.eventually_lt_const hb).exists
    have hpos' := pow_pos (zero_lt_one.trans (hc j)) d
    have hval : 1<b/c j^d := (lt_div_iff₀ hpos').mpr (by simpa using hj)
    obtain ⟨n₀,hn⟩ := eventually_atTop.mp ((hgrid j).eventually_lt_const hval)
    filter_upwards [near j n₀] with R h
    obtain ⟨n,hi,_,hhi⟩ := h
    apply hhi.trans_lt
    rw [mul_comm]; exact (lt_div_iff₀ hpos').mp (hn (n+1) (hi.trans (Nat.le_succ _)))

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β κ C t : ℝ}

/-- Any positive polynomial L¹ rate suffices for convergence along every real radius.
Positivity of the field lets us interpolate between a countable collection of geometric grids. -/
theorem spatialMean_convergence_of_rate (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) (hκ : 0<κ) (hC : 0≤C)
    (hbound : ∀ᶠ R : ℝ in atTop, (∫ ω, |spatialMean α β R t (N ω)-1| ∂P) ≤ C*R^(-κ)*(Real.log R)^(κ/2)) :
    (∀ᵐ ω ∂P, Tendsto (fun R => spatialMean α β R t (N ω)) atTop (𝓝 1)) ∧
    Tendsto (fun R => ∫ ω, |spatialMean α β R t (N ω)-1| ∂P) atTop (𝓝 0) := by
  let U := fun R ω => spatialMean α β R t (N ω)
  let m := fun R => ∫ ω, |U R ω-1| ∂P
  have hm (R : ℝ) : 0≤m R := integral_nonneg (fun _ => abs_nonneg _)
  have decay : ∀ᶠ R in atTop, m R ≤ C*R^(-(κ/2)) := by
    filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with R h hr
    have hrp := zero_lt_one.trans_le hr
    have hh := Real.rpow_le_rpow (Real.log_nonneg hr) (Real.log_le_self hrp.le) (by positivity : 0≤κ/2)
    apply h.trans ((mul_le_mul_of_nonneg_left hh (mul_nonneg hC (Real.rpow_nonneg hrp.le _))).trans_eq _)
    rw [mul_assoc,← Real.rpow_add hrp,show -κ+κ/2= -(κ/2) by ring]
  have lim : Tendsto m atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall hm) decay
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0<κ/2)).const_mul C
  refine ⟨?_,lim⟩
  let c := fun j : ℕ => 1+1/((j:ℝ)+1)
  have hc (j : ℕ) : 1<c j := by dsimp [c]; simpa using add_lt_add_left (by positivity : 0<1/((j:ℝ)+1)) 1
  have hc1 : Tendsto c atTop (𝓝 1) := by
    simpa [c] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
  have geo (k : ℝ) (hk : 1<k) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => U (k^n) ω) atTop (𝓝 1) := by
    let v := fun n : ℕ => m (k^n)
    have hk0 := zero_lt_one.trans hk
    have hbase : k^(-(κ/2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hk (by linarith)
    have hdom := (tendsto_pow_atTop_atTop_of_one_lt hk).eventually decay
    have hs : Summable v := by
      apply Summable.of_norm_bounded_eventually_nat ((summable_geometric_of_lt_one (Real.rpow_nonneg hk0.le _) hbase).mul_left C)
      filter_upwards [hdom] with n h
      rw [Real.norm_of_nonneg (hm _)]
      simpa only [v,← Real.rpow_natCast_mul hk0.le,← Real.rpow_mul_natCast hk0.le,mul_comm (n:ℝ)] using h
    let Z := fun n : ℕ => fun ω => U (k^n) ω-1
    have hi (n : ℕ) : Integrable (Z n) P := (integrable_spatialMean (R := k^n) hN hα hα2 hd hβ ht).sub (integrable_const 1)
    have normeq (n : ℕ) : eLpNorm (Z n) 1 P = ENNReal.ofReal (v n) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable]
      change _ = ENNReal.ofReal (∫ ω, |Z n ω| ∂P)
      rw [ofReal_integral_eq_lintegral_ofReal (hi n).abs (ae_of_all _ fun _ => abs_nonneg _)]
      simp only [Real.eNorm_eq_ofReal_abs]
    have hfin : (∑' n,eLpNorm (Z n) 1 P)≠∞ := by simp_rw [normeq]; exact hs.tsum_ofReal_ne_top
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hfin] with ω hω
    rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
    exact hω.tendsto_atTop_zero
  filter_upwards [ae_spatial_mass_monotone hN hα hα2 hd hβ ht,ae_all_iff.mpr (fun j => geo (c j) (hc j))] with ω hω hg
  let H := fun R => ∫ x, uStar α β (N ω) (t,x) ∂WindowFubini.boxMeasure d R
  have hn : ∀ R>0,0≤H R := fun _ _ => integral_nonneg (fun _ => uStar_nonneg _ _ _ _)
  have heq (R : ℝ) : spatialMean α β R t (N ω)=H R/(2*R)^d := by dsimp [spatialMean,H]; ring
  apply (radial_mean_interpolate hω hn hc hc1 (fun j => (hg j).congr (fun n => heq _))).congr
  exact fun _ => (heq _).symm

end StablePAM
