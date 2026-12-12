import StablePAM.Moments.SmallMarkLimit
import StablePAM.Solution.Version

/-! The small-mark limits and their moment bounds for an arbitrary bounded range
of couplings, as needed in manuscript Lemma 5.6. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace StablePAM
attribute [local irreducible] cutoffSol cutoffKernel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lp_limit_with_moment_rate {p δ : ℝ} (hp : 1<p) (hδ : 0<δ) (U : ℝ → Ω → ℝ≥0∞)
    (hm : ∀ a, Measurable (U a)) {W D : ℝ≥0∞} (hW : W≠∞) (hD : D≠∞)
    (hu : ∀ a ∈ Ioc (0:ℝ) 1, (∫⁻ ω,U a ω^p ∂P) ≤ W)
    (hc : ∀ a' ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioc (0:ℝ) 1, a'≤a →
      (∫⁻ ω, ‖(U a' ω).toReal-(U a ω).toReal‖ₑ ^ p ∂P) ≤ D*ENNReal.ofReal (a^δ)) :
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P, eLpNorm Z (ENNReal.ofReal p) P ≤ W^(1/p) ∧
      (∀ a ∈ Ioc (0:ℝ) 1, eLpNorm (fun ω => (U a ω).toReal-Z ω) (ENNReal.ofReal p) P ≤
        (D*ENNReal.ofReal (a^δ))^(1/p)) ∧
      Tendsto (fun a => eLpNorm (fun ω => (U a ω).toReal-Z ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp
  have he (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) :
      eLpNorm (fun ω => (U a ω).toReal) (ENNReal.ofReal p) P ≤ W^(1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (hm a).ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hp0).le
    refine (lintegral_mono fun ω => ?_).trans (hu a ha)
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
  obtain ⟨Z,hZ⟩ := lpLimit_of_moment (P := P) (C := D.toReal) hp hδ (fun a ω => (U a ω).toReal)
    (fun a ha => (he a ha).trans_lt ((ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le hW).lt_top))
    (by simpa only [ENNReal.ofReal_toReal hD] using hc)
  simp only [ENNReal.ofReal_toReal hD] at hZ
  have hpow : Tendsto (fun a : ℝ => a^δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hδ.ne'] using ((Real.continuous_rpow_const hδ.le).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hDpow := ENNReal.Tendsto.const_mul (a := D) (ENNReal.tendsto_ofReal hpow) (Or.inr hD)
  have hrate : Tendsto (fun a : ℝ => (D*ENNReal.ofReal (a^δ))^(1/p)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using
      (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp hDpow
  have hz : Tendsto (fun a => eLpNorm (fun ω => (U a ω).toReal-Z ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate (Eventually.of_forall fun _ => zero_le)
      (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with a ha using hZ a ha)
  refine ⟨Z,?_,hZ,hz⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [zero_add] using hz.add_const (W^(1/p)))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with a ha
  let F := fun ω => (U a ω).toReal
  let G := fun ω => F ω-Z ω
  have eqn : (Z : Ω → ℝ) = F-G := by ext ω; simp [F,G]
  calc
    eLpNorm Z (ENNReal.ofReal p) P = eLpNorm (F-G) (ENNReal.ofReal p) P := congrArg (fun f : Ω → ℝ => eLpNorm f (ENNReal.ofReal p) P) eqn
    _ ≤ eLpNorm F (ENNReal.ofReal p) P + eLpNorm G (ENNReal.ofReal p) P := eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hp.le)
    _ ≤ _ := by rw [add_comm]; exact add_le_add le_rfl (he a ha)

variable {d : ℕ} {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β b p l : ℝ}

theorem bounded_small_kernel_limit (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (hβ : 0≤β) (hb : β≤b)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (y : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) (hq : l≤q.1) :
    let W := heatMomentEnvelope l (boundedSmallMarkRate d α p (max 1 (b^p))) p (kprof heat l y) q
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P, eLpNorm Z (ENNReal.ofReal p) P ≤ W^(1/p) ∧
      (∀ a ∈ Ioc (0:ℝ) 1, eLpNorm (fun ω => (cutoffKernel α β a 1 (N ω) l y q).toReal-Z ω) (ENNReal.ofReal p) P ≤
        ((ENNReal.ofReal (β^p)*W)*ENNReal.ofReal (a^(p-α)))^(1/p)) ∧
      Tendsto (fun a => eLpNorm (fun ω => (cutoffKernel α β a 1 (N ω) l y q).toReal-Z ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  intro W
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hM := (Real.rpow_le_rpow hβ hb hp0.le).trans (le_max_right 1 (b^p))
  have hW : W≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  apply lp_limit_with_moment_rate (ha.trans hp) (sub_pos.mpr hp)
    (fun a ω => cutoffKernel α β a 1 (N ω) l y q)
    (fun a => (measurable_cutoffKernel (N := N) (α := α) (β := β) (a := a) (b := 1) l y).comp (measurable_const.prodMk measurable_id))
    hW (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW)
    (fun k hk => bounded_small_kernel_moment hN ha hβ (le_max_left ..) hM hk hp hp2 hd y q hq)
  intro a' ha' a hcut hle
  apply (bounded_small_kernel_cauchy hN ha hβ (le_max_left ..) hM ha'.1 hle hcut.2 hp hp2 hd y q hq).trans_eq
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hβ _)]; simp only [W] <;> ac_rfl

theorem bounded_small_field_limit (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (hβ : 0≤β) (hb : β≤b)
    (hp : α<p) (hp2 : p<2) (hd : (d:ℝ)*(p-1)/2<1) (q : ℝ × (Fin d → ℝ)) (hq : 0≤q.1) :
    let W := ENNReal.ofReal (2*Real.exp (boundedSmallMarkRate d α p (max 1 (b^p))*q.1))
    ∃ Z : Lp ℝ (ENNReal.ofReal p) P, eLpNorm Z (ENNReal.ofReal p) P ≤ W^(1/p) ∧
      (∀ a ∈ Ioc (0:ℝ) 1, eLpNorm (fun ω => (cutoffSol α β a 1 (N ω) q).toReal-Z ω) (ENNReal.ofReal p) P ≤
        ((ENNReal.ofReal (β^p)*W)*ENNReal.ofReal (a^(p-α)))^(1/p)) ∧
      Tendsto (fun a => eLpNorm (fun ω => (cutoffSol α β a 1 (N ω) q).toReal-Z ω) (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  intro W
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hM := (Real.rpow_le_rpow hβ hb hp0.le).trans (le_max_right 1 (b^p))
  apply lp_limit_with_moment_rate (ha.trans hp) (sub_pos.mpr hp) (fun a ω => cutoffSol α β a 1 (N ω) q)
    (fun a => (measurable_cutoffSol (N := N) (α := α) (β := β) (a := a) (b := 1)).comp (measurable_const.prodMk measurable_id))
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · intro k hk
    simpa only [W,heatMomentEnvelope,sub_zero,ENNReal.one_rpow,mul_one] using
      bounded_small_field_moment hN ha hβ (le_max_left ..) hM hk hp hp2 hd q hq
  · intro a' ha' a hcut hle
    apply (bounded_small_field_cauchy hN ha hβ (le_max_left ..) hM ha'.1 hle hcut.2 hp hp2 hd q hq).trans_eq
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hβ _)]; ac_rfl

end StablePAM
