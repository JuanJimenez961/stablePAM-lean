import StablePAM.Noise.NoisePrimitiveMartingale
import Mathlib.Data.Finset.Sort

/-! The weak maximal estimate on arbitrary finite and countable sets of observation times. -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology ENNReal NNReal
namespace StablePAM.SectionFour
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {T : ℝ}

private lemma grid_abs_submartingale (hM : Martingale M ℱ P) (τ : ℕ → ℝ) (hm : Monotone τ) :
    let 𝒢 : Filtration ℕ mΩ := ⟨fun n => ℱ (τ n),fun i j h => ℱ.mono (hm h),fun i => ℱ.le _⟩
    Submartingale (fun n ω => |M (τ n) ω|) 𝒢 P := by
  dsimp only
  refine ⟨fun n => (hM.stronglyAdapted (τ n)).norm,fun i j hij => ?_,fun i => (hM.integrable (τ i)).abs⟩
  have h := hM.2 (τ i) (τ j) (hm hij)
  filter_upwards [h,abs_condExp_ae_le_condExp_abs (μ := P) (m := ℱ (τ i)) (M (τ j))] with ω hω hi
  exact hω ▸ hi

theorem finite_grid_maximal (hM : Martingale M ℱ P) (S : Finset ℝ) (hT : T ∈ S)
    (hm : ∀ s ∈ S,s ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞)*P {ω | ∃ s ∈ S, (ε:ℝ) ≤ |M s ω|} ≤ ENNReal.ofReal (∫ ω, |M T ω| ∂P) := by
  classical
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨T,hT⟩)
  let e := S.orderIsoOfFin hn
  let x (m : ℕ) : Fin (n+1) := ⟨min m n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  let τ := fun m => (e (x m)).val
  have hτ : Monotone τ := fun _ _ h => e.monotone (show x _ ≤ x _ from min_le_min_right _ h)
  have hx (i : Fin (n+1)) : x i.val = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have hfin : τ n = T := by
    let j := e.symm ⟨T,hT⟩
    have hj : j ≤ x n := by change j.val ≤ min n n; simpa using Nat.le_of_lt_succ j.isLt
    exact le_antisymm (hm _ (e (x n)).2) (show (⟨T,hT⟩ : S) ≤ e (x n) from by simpa [j] using e.monotone hj)
  let g := fun i ω => |M (τ i) ω|
  let A := {ω | (ε:ℝ) ≤ (range (n+1)).sup' nonempty_range_add_one (fun i => g i ω)}
  have H := maximal_ineq (μ := P) (ε := ε) (grid_abs_submartingale hM τ hτ) (fun i ω => abs_nonneg _) n
  have hs : {ω | ∃ s ∈ S,(ε:ℝ) ≤ |M s ω|} ⊆ A := by
    rintro ω ⟨s,hs,h⟩
    let i := e.symm ⟨s,hs⟩
    have he : τ i.val = s := by simp [τ,hx,i]
    exact h.trans ((show |M s ω| = g i.val ω from congrArg (fun v => |M v ω|) he.symm).le.trans
      (Finset.le_sup' (fun j => g j ω) (Finset.mem_range.mpr i.isLt)))
  apply ((mul_le_mul' (le_refl (↑ε : ℝ≥0∞)) (measure_mono hs)).trans H).trans
  apply ENNReal.ofReal_le_ofReal
  change (∫ ω in A, |M (τ n) ω| ∂P) ≤ _
  rw [hfin]
  exact setIntegral_le_integral (hM.integrable T).abs (ae_of_all _ fun _ => abs_nonneg _)

theorem countable_grid_maximal (hM : Martingale M ℱ P) (q : ℕ → ℝ) (hq : ∀ n, q n ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞)*P {ω | ∃ n,(ε:ℝ) ≤ |M (q n) ω|} ≤ ENNReal.ofReal (∫ ω, |M T ω| ∂P) := by
  classical
  let E := fun n : ℕ => {ω | ∃ k < n,(ε:ℝ) ≤ |M (q k) ω|}
  have he : Monotone E := fun _ _ h ω ⟨k,hk,hε⟩ => ⟨k,hk.trans_le h,hε⟩
  have hE : (⋃ n,E n) = {ω | ∃ k,(ε:ℝ) ≤ |M (q k) ω|} := by
    ext ω; constructor
    · intro h; obtain ⟨n,k,_,hk⟩ := mem_iUnion.mp h; exact ⟨k,hk⟩
    · rintro ⟨k,hk⟩; exact mem_iUnion.mpr ⟨k+1,k,by omega,hk⟩
  have hn (n : ℕ) : (ε:ℝ≥0∞)*P (E n) ≤ ENNReal.ofReal (∫ ω, |M T ω| ∂P) := by
    let S := insert T ((range n).image q)
    have hT : T ∈ S := Finset.mem_insert_self ..
    have hb : ∀ s ∈ S,s ≤ T := by
      intro s hs; rcases Finset.mem_insert.mp hs with rfl|hs
      · rfl
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs; exact hq _
    apply (mul_le_mul' (le_refl (↑ε : ℝ≥0∞)) (measure_mono (t := {ω | ∃ s ∈ S,(ε:ℝ) ≤ |M s ω|}) ?_)).trans
      (finite_grid_maximal hM S hT hb ε)
    rintro ω ⟨k,hk,hε⟩; exact ⟨q k,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)),hε⟩
  rw [←hE,he.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le hn

end StablePAM.SectionFour
