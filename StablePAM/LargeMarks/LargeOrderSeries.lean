import StablePAM.LargeMarks.LargeOrderMoment
import StablePAM.LargeMarks.LargeOrderFactors
import StablePAM.LargeMarks.LargeOrderHeat
import StablePAM.LargeMarks.CompensatedMarkExpansion
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Absolute convergence of the signed, large-mark expansion in the critical space L^α. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b t T : ℝ}

/-- The L¹ identification on the original Poisson space also identifies the
ordinary signed series at each fixed endpoint. -/
theorem ae_hasSum_cutoffLargeCoefficient (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hac : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, HasSum (fun n => cutoffLargeCoefficient N α β a b n q ω)
      ((cutoffSol α β a b (N ω) q).toReal) := by
  obtain ⟨_,_,U,Z,hrep,hsum,hZ,hfield⟩ := cutoffSol_compensated_mark_expansion hN ha hβ hac ha1 hb q hq
  have he := tsum_eNorm_ne_top_iff_summable_norm.mpr hsum
  filter_upwards [ae_all_iff.mpr hrep,Lp.hasSum_coeFn_tsum he,hfield] with ω hU hpoint hEq
  rw [hZ.tsum_eq] at hpoint
  rw [← hEq]
  exact hpoint.congr_fun fun n => (hU n).symm

/-- Summable coefficient norms, convergence in L^α, and absolute convergence
almost surely to the cutoff solution. -/
def HasCutoffLargeLpExpansion (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β a b : ℝ) (q : ℝ × (Fin d → ℝ)) [Fact (1 ≤ ENNReal.ofReal α)] : Prop :=
  ∃ (U : ℕ → Lp ℝ (ENNReal.ofReal α) P) (Z : Lp ℝ (ENNReal.ofReal α) P),
    (∀ n, ∀ᵐ ω ∂P, U n ω = cutoffLargeCoefficient N α β a b n q ω) ∧
    Summable (fun n => ‖U n‖) ∧ HasSum U Z ∧
    ∀ᵐ ω ∂P, Z ω = (cutoffSol α β a b (N ω) q).toReal ∧
      Summable (fun n => |cutoffLargeCoefficient N α β a b n q ω|) ∧
      HasSum (fun n => cutoffLargeCoefficient N α β a b n q ω) (Z ω)

theorem cutoffLargeCoefficient_hasSum_Lp_of_majorant (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hac : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (q : ℝ × (Fin d → ℝ)) (hq : 0 ≤ q.1) (f : ℕ → ℝ) (hf : Summable f)
    (hbound : ∀ n, eLpNorm (cutoffLargeCoefficient N α β a b n q) (ENNReal.ofReal α) P ≤ ENNReal.ofReal (f n)) :
    letI : Fact (1 ≤ ENNReal.ofReal α) := ⟨by simpa using ENNReal.ofReal_le_ofReal ha.le⟩
    HasCutoffLargeLpExpansion N P α β a b q := by
  letI : Fact (1 ≤ ENNReal.ofReal α) := ⟨by simpa using ENNReal.ofReal_le_ofReal ha.le⟩
  let F := fun n => cutoffLargeCoefficient N α β a b n q
  have hmem n : MemLp (F n) (ENNReal.ofReal α) P := (hbound n).trans_lt ENNReal.ofReal_lt_top
  let U := fun n => (hmem n).toLp (F n)
  have hrep n : (fun ω => U n ω) =ᵐ[P] F n := (hmem n).coeFn_toLp
  have hsum : (∑' n, eLpNorm (F n) (ENNReal.ofReal α) P) ≠ ∞ :=
    ne_top_of_le_ne_top hf.tsum_ofReal_ne_top (tsum_le_tsum hbound)
  have he : (∑' n, ‖U n‖ₑ) ≠ ∞ := by simpa only [U,Lp.eNorm_toLp] using hsum
  have hn := tsum_eNorm_ne_top_iff_summable_norm.mp he
  refine ⟨U,∑' n,U n,hrep,hn,hn.of_norm.hasSum,?_⟩
  filter_upwards [ae_all_iff.mpr hrep, Lp.hasSum_coeFn_tsum he,
    summable_norm_of_tsum_eLpNorm_ne_top (Fact.out : 1 ≤ ENNReal.ofReal α) hsum,
    ae_hasSum_cutoffLargeCoefficient hN ha hβ hac ha1 hb q hq] with ω h1 h2 h3 h4
  have hz : HasSum (fun n => F n ω) ((∑' n,U n) ω) := h2.congr_fun fun n => (h1 n).symm
  exact ⟨hz.unique h4,h3,hz⟩

/-- Sum the positive-order norm estimates without converting a possibly
infinite eLpNorm to a real number. -/
private theorem positive_norm_sum_of_gamma {K c v L γ : ℝ}
    (F : ℕ → Ω → ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hv : 0 ≤ v) (hvL : v ≤ L)
    (hg : 0 < γ) (hg1 : γ ≤ 1) (hp : 0 < α)
    (H : ∀ n : ℕ, eLpNorm (F n) (ENNReal.ofReal α) P ≤
      ENNReal.ofReal (K*(c*v)^n / (Real.Gamma (1+(n:ℝ)*γ))^(1/α))) :
    (∑' n : ℕ, eLpNorm (F (n+1)) (ENNReal.ofReal α) P) ≤
      ENNReal.ofReal ((∑' n : ℕ, K*(c*max 1 L)^(n+1) /
        (Real.Gamma (1+((n+1:ℕ):ℝ)*γ))^(1/α))*v) := by
  let g := fun n : ℕ => K*(c*v)^n/(Real.Gamma (1+(n:ℝ)*γ))^(1/α)
  have hm n : 0 ≤ g n := by
    have harg : 0 < 1+(n:ℝ)*γ := by positivity
    exact div_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg hc hv) n))
      (Real.rpow_nonneg (Real.Gamma_pos_of_pos harg).le _)
  have hs : Summable (fun n : ℕ => g (n+1)) := by
    apply (summable_nat_add_iff 1).mpr
    simpa only [g,mul_div_assoc] using (summable_largeOrderGamma (mul_nonneg hc hv) hg hg1 hp).mul_left K
  apply (tsum_le_tsum (fun n : ℕ => H (n+1))).trans
  change (∑' n : ℕ, ENNReal.ofReal (g (n+1))) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ => hm (n+1)) hs]
  exact ENNReal.ofReal_le_ofReal (largeOrderGamma_bounded_sum hK hc hv hvL hg hg1 hp)

/-- The series of actual signed finite-cutoff coefficients converges absolutely
in L^α, and its sum is the cutoff field at the given point. -/
theorem cutoffLargeCoefficient_hasSum_Lp (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hac : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (ht : 0 ≤ t) (htT : t ≤ T) (x : Fin d → ℝ) :
    letI : Fact (1 ≤ ENNReal.ofReal α) := ⟨by simpa using ENNReal.ofReal_le_ofReal ha.le⟩
    HasCutoffLargeLpExpansion N P α β a b (t,x) := by
  have ha0 := zero_lt_one.trans ha
  have hg : 0 < heatChaosGamma d α := sub_pos.mpr hd
  have hg1 : heatChaosGamma d α ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha.le)) zero_le_two)
  have hmark : 0 ≤ (α*β^α*Real.log b)^(1/α) := by positivity [Real.log_nonneg hb]
  have hc := largeOrderNormRate_nonneg ha ha2 hd (ht.trans htT)
  refine cutoffLargeCoefficient_hasSum_Lp_of_majorant hN ha hβ hac ha1 hb (t,x) ht _ ?_
    (cutoffLargeCoefficient_eLpNorm_le hN ha ha2 hd hβ hβ1 hac ha1 hb ht htT x)
  simpa only [mul_div_assoc] using (summable_largeOrderGamma (mul_nonneg hc hmark) hg hg1 ha0).mul_left
    (largeOrderNormBase d α T)

/-- On bounded mark-norm intervals, the sum of all positive-order norms is at
most a finite constant times the first power of the mark norm. The constant is
independent of both cutoffs, the coupling, the observation point and time t ≤ T. -/
theorem cutoffLargeCoefficient_positive_norm_sum_le (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hac : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (ht : 0 ≤ t) (htT : t ≤ T) (x : Fin d → ℝ) {L : ℝ}
    (hL : (α*β^α*Real.log b)^(1/α) ≤ L) :
    (∑' n : ℕ, eLpNorm (cutoffLargeCoefficient N α β a b (n+1) (t,x)) (ENNReal.ofReal α) P) ≤
      ENNReal.ofReal ((∑' n : ℕ, largeOrderNormBase d α T * (largeOrderNormRate d α T * max 1 L)^(n+1) /
        (Real.Gamma (1+((n+1:ℕ):ℝ)*heatChaosGamma d α))^(1/α)) * (α*β^α*Real.log b)^(1/α)) := by
  have ha0 := zero_lt_one.trans ha
  have hg : 0 < heatChaosGamma d α := sub_pos.mpr hd
  have hg1 : heatChaosGamma d α ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha.le)) zero_le_two)
  have hmark : 0 ≤ (α*β^α*Real.log b)^(1/α) := by positivity [Real.log_nonneg hb]
  exact positive_norm_sum_of_gamma (P := P) (α := α) (K := largeOrderNormBase d α T)
    (c := largeOrderNormRate d α T) (v := (α*β^α*Real.log b)^(1/α)) (L := L) (γ := heatChaosGamma d α)
    (fun n => cutoffLargeCoefficient N α β a b n (t,x))
    (largeOrderNormBase_nonneg ha) (largeOrderNormRate_nonneg ha ha2 hd (ht.trans htT))
    hmark hL hg hg1 ha0 (cutoffLargeCoefficient_eLpNorm_le hN ha ha2 hd hβ hβ1 hac ha1 hb ht htT x)

/-- The uniform constant in the positive-order estimate for mark mass at most Λ. -/
noncomputable def largeOrderBudgetConstant (d : ℕ) (α T Λ : ℝ) : ℝ :=
  ∑' n : ℕ, largeOrderNormBase d α T * (largeOrderNormRate d α T * max 1 (Λ^(1/α)))^(n+1) /
    (Real.Gamma (1+((n+1:ℕ):ℝ)*heatChaosGamma d α))^(1/α)

theorem largeOrderBudgetConstant_nonneg {Λ : ℝ} (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (hT : 0≤T) : 0≤largeOrderBudgetConstant d α T Λ := by
  have hg : 0 < heatChaosGamma d α := sub_pos.mpr hd
  have hK := largeOrderNormBase_nonneg (d := d) (T := T) ha
  have hc := largeOrderNormRate_nonneg ha ha2 hd hT
  apply tsum_nonneg
  intro n
  have harg : 0 < 1+((n+1:ℕ):ℝ)*heatChaosGamma d α := by positivity
  exact div_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg hc (zero_le_one.trans (le_max_left ..))) _))
    (Real.rpow_nonneg (Real.Gamma_pos_of_pos harg).le _)

/-- Under the manuscript's condition α β^α log b ≤ Λ, the positive-order
coefficient norms sum to at most C(d,α,T,Λ) (α β^α log b)^(1/α). -/
theorem cutoffLargeCoefficient_positive_norm_sum_le_of_budget (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hac : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (ht : 0 ≤ t) (htT : t ≤ T) (x : Fin d → ℝ) {Λ : ℝ} (hΛ : α*β^α*Real.log b ≤ Λ) :
    (∑' n : ℕ, eLpNorm (cutoffLargeCoefficient N α β a b (n+1) (t,x)) (ENNReal.ofReal α) P) ≤
      ENNReal.ofReal (largeOrderBudgetConstant d α T Λ * (α*β^α*Real.log b)^(1/α)) := by
  have ha0 := zero_lt_one.trans ha
  have hm : 0≤α*β^α*Real.log b := by positivity [Real.log_nonneg hb]
  exact cutoffLargeCoefficient_positive_norm_sum_le hN ha ha2 hd hβ hβ1 hac ha1 hb ht htT x
    (Real.rpow_le_rpow hm hΛ (one_div_pos.mpr ha0).le)

end StablePAM
