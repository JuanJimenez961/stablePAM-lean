import StablePAM.Blocks.SpatialBlockObstruction
import StablePAM.Blocks.BoundedBudgetNecessity

/-! The complete logical reduction of the weak limit criterion to the two-large-atom
lower bound on the total of the actual block tails. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace StablePAM
open SectionFour

/-- The simultaneous exponent choices in the independent-block argument. -/
theorem exists_spatialBlockExponents {d : ℕ} {α : ℝ} (hd : 0<d) (ha : 1<α) :
    ∃ q φ : ℝ, 1<q ∧ α-1/d<q ∧ q<α ∧ (d:ℝ)*(1-q/α)<φ ∧ φ<1/α := by
  have h0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have ha0 := zero_lt_one.trans ha
  obtain ⟨q,hq,hqa⟩ := exists_between (max_lt ha (sub_lt_self α (one_div_pos.mpr h0)))
  have hq' := (le_max_right (1:ℝ) (α-1/d)).trans_lt hq
  have hx : (d:ℝ)*(α-q)<1 := by
    have h := (lt_div_iff₀ h0).mp (show α-q<1/d by linarith)
    linarith only [h,show (α-q)*(d:ℝ)=d*(α-q) by ring]
  have hx' : (d:ℝ)*(1-q/α)<1/α := (lt_div_iff₀ ha0).mpr (by
    rw [show (d:ℝ)*(1-q/α)*α=d*(α-q) by field_simp]; exact hx)
  obtain ⟨φ,h₁,h₂⟩ := exists_between hx'
  exact ⟨q,φ,(le_max_left ..).trans_lt hq,hq',hqa,h₁,h₂⟩

/-- Critical criterion, conditional solely on aggregate lower tails of the full PAM
block masses along unbounded-budget sequences. -/
theorem fullWindowLaw_weak_iff_of_spatialBlockTails
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α t B : ℝ} {β : ℝ → ℝ}
    (hN : SatisfiesMecke N P (intensity d α)) (hdim : 0<d) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (ht : 0<t) (hβ : ∀ᶠ R in atTop, 0<β R ∧ β R≤B)
    (hpair : ∀ {q φ : ℝ}, 1<q → α-1/d<q → q<α → (d:ℝ)*(1-q/α)<φ → φ<1/α →
      ∀ R : ℕ → ℝ, Tendsto R atTop atTop → Tendsto (fun n => comparisonRate α (β (R n)) (R n)) atTop atTop →
      ∀ z>0, Tendsto (fun n => ∑ i ∈ spatialBlockIndices d (R n) ((R n)^φ),
        P.real {ω | z < spatialBlockMass N α (β (R n)) t (R n) ((R n)^φ) (spatialBlockRadius d t (R n)) i ω}) atTop atTop) :
    Tendsto (fun R => fullWindowProbabilityLaw N P α (β R) R t) atTop
      (𝓝 (sharpBoxProbabilityLaw d α t (standardStableLaw α ha ha2))) ↔
    Tendsto (fun R => comparisonRate α (β R) R) atTop (𝓝 0) := by
  have hβ' := hβ.mono fun _ h => h.1
  constructor
  · intro hw
    classical
    by_cases hh : ∃ A : ℝ, ∀ᶠ R in atTop, comparisonRate α (β R) R ≤ A
    · exact comparisonRate_tendsto_zero_of_bounded_weak hN hdim ha ha2 hd ht hβ' hh.choose_spec hw
    exfalso
    push_neg at hh
    have H (n : ℕ) : ∃ R : ℝ, (n:ℝ)≤R ∧ (n:ℝ)<comparisonRate α (β R) R := frequently_atTop.mp (hh (n:ℝ)) n
    choose R hR hb using H
    have hRn : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
    have hBn : Tendsto (fun n => comparisonRate α (β (R n)) (R n)) atTop atTop := tendsto_atTop_mono (fun n => (hb n).le) tendsto_natCast_atTop_atTop
    obtain ⟨q,φ,hq,hq',hqa,hφ,hφ'⟩ := exists_spatialBlockExponents (α := α) hdim ha
    exact not_tendsto_fullWindowLaw_of_spatialBlockTails hN hdim ha ha2 hd ht hq hqa hφ hφ' hRn (hRn.eventually hβ) (hBn.eventually_ge_atTop 1) (hpair hq hq' hqa hφ hφ' R hRn hBn) _ (hw.comp hRn)
  · exact fullWindowLaw_tendsto_sharpBoxLaw hN hdim ha ha2 hd ht hβ'

end StablePAM
