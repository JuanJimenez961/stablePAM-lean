import StablePAM.Moments.SpatialCutoffMoment
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Localization with the Euclidean radius on the manuscript coordinate space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace StablePAM
variable {d : ℕ}

def euclideanTruncSet (t : ℝ) (x : Fin d → ℝ) (γ L : ℝ) : Set (Atom (Fin d → ℝ)) :=
  {z | z.1 ∈ Ioo 0 t ∧ L * (1 + ‖WithLp.toLp 2 (z.2.1 - x)‖) ^ γ < z.2.2}

theorem measurableSet_euclideanTruncSet (t : ℝ) (x : Fin d → ℝ) (γ L : ℝ) :
    MeasurableSet (euclideanTruncSet t x γ L) := by
  have hm := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).continuous.measurable
  have hdist : Measurable fun p : Atom (Fin d → ℝ) => ‖WithLp.toLp 2 (p.2.1 - x)‖ :=
    (hm.comp ((measurable_fst.comp measurable_snd).sub measurable_const)).norm
  exact (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_lt
    (measurable_const.mul ((measurable_const.add hdist).pow_const γ)) (measurable_snd.comp measurable_snd))

private lemma compare_radii :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Fin d → ℝ,
      ‖v‖ ≤ ‖WithLp.toLp 2 v‖ ∧ 1 + ‖WithLp.toLp 2 v‖ ≤ C * (1 + ‖v‖) := by
  let K : ℝ≥0 := (Fintype.card (Fin d) : ℝ≥0) ^ ((1/(2:ℝ≥0∞)).toReal)
  refine ⟨max 1 (K:ℝ),le_max_left _ _,?_⟩
  intro v
  have hup := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).dist_le_mul v 0
  have hlo := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul (WithLp.toLp 2 v) 0
  have e : WithLp.toLp 2 (0 : Fin d → ℝ) = 0 := rfl
  simp only [e,dist_zero_right] at hup
  simp only [WithLp.ofLp_toLp,WithLp.ofLp_zero,dist_zero_right,NNReal.coe_one,one_mul] at hlo
  refine ⟨hlo,?_⟩
  rw [mul_add,mul_one]
  apply add_le_add (le_max_left _ _)
  exact hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

/-- A shared pair of orders works for every Euclidean threshold. The probability
of deleting any mark tends to zero as the threshold increases. -/
theorem exists_two_euclidean_void_moments (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) :
    ∃ γ p p' : ℝ, (d:ℝ) < γ*α ∧ α < p ∧ p < p' ∧ p' < 2 ∧ (d:ℝ)*(p'-1)/2 < 1 ∧
      ∀ (t : ℝ) (x : Fin d → ℝ),
        Tendsto (fun L : ℝ => P {ω | N ω (euclideanTruncSet t x γ L) ≠ 0}) atTop (𝓝 0) ∧
        ∀ L : ℝ, 0 ≤ L → ∃ A : ℝ, 1 ≤ A ∧ ∀ r ∈ ({p,p'} : Set ℝ),
          (∀ {a : ℝ}, 0 < a → ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ t →
            ∫⁻ ω, voidInd (euclideanTruncSet t x γ L) (N ω) * cutoffSolTop α β a (N ω) q^r ∂P ≤
              spatialEnvelope x A q) ∧
          (∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y^r * spatialEnvelope x A (s,y)) < ∞ := by
  obtain ⟨γ,p,p',hγα,hp,hpp,hp2,hd',H⟩ := exists_two_void_moments hN hα hα2 hd hβ
  obtain ⟨C,hC,hcomp⟩ := compare_radii (d := d)
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg d).trans hγα.le) (zero_lt_one.trans hα)
  refine ⟨γ,p,p',hγα,hp,hpp,hp2,hd',?_⟩
  intro t x
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_prob_truncSet hN (zero_lt_one.trans hα) t x hγα) (Eventually.of_forall fun _ => zero_le)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    apply measure_mono
    intro ω hω he
    apply hω (measure_mono_null _ he)
    intro z hz
    exact ⟨hz.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (add_le_add_right (hcomp _).1 _) hγ) hL) hz.2⟩
  · intro L hL
    have hc : 0 ≤ C := zero_le_one.trans hC
    obtain ⟨A,hA,he⟩ := H t x (L*C^γ) (mul_nonneg hL (Real.rpow_nonneg hc _))
    have sub : truncSet t x γ (L*C^γ) ⊆ euclideanTruncSet t x γ L := by
      intro z hz
      refine ⟨hz.1,lt_of_le_of_lt ?_ hz.2⟩
      rw [mul_assoc,← Real.mul_rpow hc (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hcomp _).2 hγ) hL
    refine ⟨A,hA,fun r hr => ⟨?_,(he r hr).2⟩⟩
    intro a ha q hq ht
    apply le_trans _ ((he r hr).1 ha q hq ht)
    apply lintegral_mono
    intro ω
    apply mul_le_mul' _ le_rfl
    unfold voidInd
    by_cases h : N ω (euclideanTruncSet t x γ L) = 0
    · simp [h,measure_mono_null sub h]
    · simp [h]
end StablePAM
