import StablePAM.Blocks.SpatialIndependentBlocks
import StablePAM.Blocks.SpatialBlockScales
import StablePAM.Comparison.WassersteinWeak

/-! Reduction of the normalized full solution to independent true block laws along
any sequence with unbounded critical budget and bounded coupling. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace StablePAM
open SectionFour

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- Independent-block reduction in vanishing coupling distance, with a general finite
bound on the coupling. Both the independent block law and the full law concern the
actual solution at the indicated parameters. -/
theorem tendsto_wassersteinOne_spatialIndependentSumLaw {ι : Type*} {l : Filter ι}
    {α q φ t B : ℝ} {β R : ι → ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (hdim : 0<d) (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t)
    (hq : 1<q) (hqa : q<α) (hφ : (d:ℝ)*(1-q/α)<φ) (hφ1 : φ≤1)
    (hR : Tendsto R l atTop) (hβ : ∀ᶠ i in l, 0<β i ∧ β i≤B)
    (hbudget : ∀ᶠ i in l, 1≤comparisonRate α (β i) (R i)) :
    Tendsto (fun i => wassersteinOne (fullWindowLaw N P α (β i) (R i) t)
        (spatialIndependentSumLaw N P α (β i) t (R i) ((R i)^φ) (spatialBlockRadius d t (R i)))) l (𝓝 0) := by
  let M := 1+8*Real.exp (levelRate d α B 1 (upperExponent d α) q*t)
  have hM : 0≤M := by dsimp [M]; positivity
  have ha0 := zero_lt_one.trans ha
  have hq0 := zero_lt_one.trans hq
  have hφ0 : 0<φ := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hdim) (sub_pos.mpr ((div_lt_one ha0).mpr hqa))) hφ.le
  have hlim := (spatialBlockScale_errors (M := M) hdim ha0 hq0 ht hφ hM).comp hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := _) tendsto_const_nhds (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim) (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hR.eventually_gt_atTop 1,hβ,hbudget,hR.eventually (spatialBlockScale_geometry hdim ht hφ0 hφ1)] with i hRi hβi hBud hgeo
  have hmom := uStar_centered_q_moment_bounded hN ha ha2 hd hβi.1.le hβi.2 ht.le hq hqa
  have H := wassersteinOne_spatialIndependentSumLaw_of_moment hN ha ha2 hd ht hβi.1 hM hq hqa (fun x => (hmom x).1) (fun x => (hmom x).2) hgeo.1 hgeo.2.1 hgeo.2.2
  apply H.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr := zero_lt_one.trans hRi
  have hpos : (0:ℝ)≤12*(d:ℝ)*Real.exp (-(spatialBlockRadius d t (R i))^2/(2*t))*(2*R i)^d +
      2^(1/q)*3^((d:ℝ)*(1-1/q))*M^(1/q)*(spatialBlockRadius d t (R i))^((d:ℝ)*(1-1/q))*
        (2*(d:ℝ)*4^d*(R i)^d*(spatialBlockRadius d t (R i))/(R i)^φ)^(1/q) := by
    have := hgeo.1; positivity
  apply mul_le_mul_of_nonneg_right _ hpos
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_coupling_le_log ha0 hβi.1 hRi hBud) (Real.rpow_nonneg hr.le _)

end StablePAM
