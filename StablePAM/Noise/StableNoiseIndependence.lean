import StablePAM.Noise.DisjointNoise
import StablePAM.Corollaries.RectangleStableLaw
import Mathlib.Probability.Independence.Process.Basic

/-! Stable noise integrals depend measurably on their own restrictions. This gives
mutual independence of the limiting processes for boxes with null intersections. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace StablePAM
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

theorem IsDetStableIntegral.exists_restrict_version {g : SpaceTime d → ℝ} {Z : Ω → ℝ}
    (hZ : IsDetStableIntegral N P α g Z) (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q)
    (A : Set (Atom (Fin d → ℝ))) (hs : ∀ p ∉ A, g (p.1,p.2.1) = 0) :
    ∃ f : Measure (Atom (Fin d → ℝ)) → ℝ, Measurable f ∧ (fun ω => f ((N ω).restrict A)) =ᵐ[P] Z := by
  have hi : Tendsto invLevel atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  obtain ⟨v,_,hv⟩ := (hZ.inMeasure.comp hi).exists_seq_tendsto_ae
  let F := fun n (m : Measure (Atom (Fin d → ℝ))) => detMarkIntegral α g (Ioi (invLevel (v n))) m
  have hm (n : ℕ) : Measurable (F n) :=
    (measurable_integral_nonnegative (measurable_markAmplitude hg measurableSet_Ioi)
      (markAmplitude_nonneg hg0 (Ioi_subset_Ioi (invLevel_pos (v n)).le))).sub measurable_const
  refine ⟨fun m => limsup (fun n => F n m) atTop,Measurable.limsup hm,?_⟩
  filter_upwards [hv] with ω hω
  apply Tendsto.limsup_eq
  apply hω.congr
  intro n
  unfold F detMarkIntegral compInt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
    simp only [markAmplitude,hs p hp,zero_mul])]
  rfl

/-- The index of each process can be uncountable. Independent scattering holds for
arbitrary versions of the limits, under pairwise null intersections of the supporting sets. -/
theorem iIndepFun_detStableProcess {J : Type*} {T : J → Type*}
    (hN : SatisfiesMecke N P (intensity d α)) (A : J → Set (Atom (Fin d → ℝ)))
    (hm : ∀ j, MeasurableSet (A j)) (hd : ∀ i j, i≠j → intensity d α (A i ∩ A j) = 0)
    {g : (j : J) → T j → SpaceTime d → ℝ} (hg : ∀ j t, Measurable (g j t)) (hg0 : ∀ j t q, 0≤g j t q)
    (hs : ∀ j t p, p ∉ A j → g j t (p.1,p.2.1)=0)
    {Z : (j : J) → T j → Ω → ℝ} (hZ : ∀ j t, IsDetStableIntegral N P α (g j t) (Z j t)) :
    iIndepFun (fun j ω t => Z j t ω) P := by
  choose F hF he using fun j t => (hZ j t).exists_restrict_version (hg j t) (hg0 j t) (A j) (hs j t)
  have hi := (iIndepFun_restrict_noise hN A hm hd).comp (fun j m t => F j t m)
    (fun j => Measurable.of_eval fun t => hF j t)
  exact hi.process_congr he

namespace SectionFour

theorem rectangle_stable_process_independent {J : Type*} (hN : SatisfiesMecke N P (intensity d α))
    (l u : J → Fin d → ℝ) (hd : ∀ i j, i≠j → volume (scaledRectangle (l i) (u i) 1 ∩ scaledRectangle (l j) (u j) 1) = 0)
    {Z : J → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ j (t : ℝ≥0), IsDetStableIntegral N P α (rectangleSharpAmplitude (l j) (u j) α 1 t) (Z j t)) :
    iIndepFun (fun j ω t => Z j t ω) P := by
  let A := fun j => (univ : Set ℝ) ×ˢ (scaledRectangle (l j) (u j) 1 ×ˢ (univ : Set ℝ))
  apply iIndepFun_detStableProcess hN A
    (fun j => MeasurableSet.univ.prod (measurableSet_Icc.prod MeasurableSet.univ))
    (g := fun j (t : ℝ≥0) => rectangleSharpAmplitude (l j) (u j) α 1 t)
  · intro i j hij
    simp only [A,prod_inter_prod,inter_self,intensity,Measure.prod_prod,hd i j hij,zero_mul,mul_zero]
  · exact fun j t => measurable_rectangleSharpAmplitude _ _
  · exact fun j t => rectangleSharpAmplitude_nonneg _ _ zero_le_one
  · intro j t p hp
    apply indicator_of_notMem
    exact fun h => hp ⟨trivial,h.2,trivial⟩
  · exact hZ

end SectionFour
end StablePAM
