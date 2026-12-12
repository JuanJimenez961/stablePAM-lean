import StablePAM.Blocks.PairCoefficient
import StablePAM.Noise.DisjointNoise

/-! The three factors of the two-atom coefficient are mutually independent,
jointly over all lower cutoffs, on the three consecutive time intervals. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ}
private abbrev A (d : ℕ) := Atom (Fin d → ℝ)

noncomputable def pairCoefficientFactor (α β t a : ℝ) (B : Measure (Fin d → ℝ)) (p v : A d)
    (m : Measure (A d)) : Fin 3 → ℝ≥0∞ :=
  ![cutoffSol α β a 1 m (p.1,p.2.1), cutoffKernel α β a 1 m p.1 p.2.1 (v.1,v.2.1),
    ∫⁻ x,cutoffKernel α β a 1 m v.1 v.2.1 (t,x) ∂B]

private def region (t : ℝ) (p v : A d) (i : Fin 3) : Set (A d) :=
  Prod.fst ⁻¹' (![Ioo (0:ℝ) p.1, Ioo p.1 v.1, Ioo v.1 t] i)

private theorem measurableSet_region (t : ℝ) (p v : A d) (i : Fin 3) : MeasurableSet (region t p v i) := by
  fin_cases i <;> exact measurableSet_Ioo.preimage measurable_fst

private theorem factor_restrict (α β t a : ℝ) (B : Measure (Fin d → ℝ)) (p v : A d)
    (m : Measure (A d)) (i : Fin 3) :
    pairCoefficientFactor α β t a B p v (m.restrict (region t p v i)) i = pairCoefficientFactor α β t a B p v m i := by
  fin_cases i
  · exact sol_restrict_open_time heat _ _ _ m 0 (p.1,p.2.1)
  · exact sol_restrict_open_time heat _ _ _ m p.1 (v.1,v.2.1)
  · exact lintegral_congr (fun x => sol_restrict_open_time heat _ _ _ m v.1 (t,x))

attribute [local irreducible] cutoffSol cutoffKernel

theorem measurable_pairCoefficientFactor {T : Type*} [MeasurableSpace T] (N : Kernel T (A d)) [IsSFiniteKernel N]
    (α β t a : ℝ) (B : Measure (Fin d → ℝ)) [SFinite B] (p v : A d) (i : Fin 3) :
    Measurable (fun z => pairCoefficientFactor α β t a B p v (N z) i) := by
  have hK := measurable_cutoffKernel (α := α) (β := β) (a := a) (b := 1) (N := N)
  fin_cases i
  · change Measurable (fun z => cutoffSol α β a 1 (N z) (p.1,p.2.1))
    exact (measurable_cutoffSol (α := α) (β := β) (a := a) (b := 1) (N := N)).comp ((measurable_const (a := (p.1,p.2.1))).prodMk measurable_id)
  · change Measurable (fun z => cutoffKernel α β a 1 (N z) p.1 p.2.1 (v.1,v.2.1))
    exact (hK p.1 p.2.1).comp ((measurable_const (a := (v.1,v.2.1))).prodMk measurable_id)
  · change Measurable (fun z => ∫⁻ x,cutoffKernel α β a 1 (N z) v.1 v.2.1 (t,x) ∂B)
    exact ((hK v.1 v.2.1).comp (show Measurable (fun z : T × (Fin d → ℝ) => ((t,z.2),z.1)) from
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst)).lintegral_prod_right' (ν := B)

theorem iIndepFun_pairCoefficientFactors {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (A d)} [IsSFiniteKernel N] {α : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (β t : ℝ) (B : Measure (Fin d → ℝ)) [SFinite B] (p v : A d) (hpv : p.1≤v.1) :
    iIndepFun (fun (i : Fin 3) ω (a : ℝ) => pairCoefficientFactor α β t a B p v (N ω) i) P := by
  let S := region t p v
  have hS := measurableSet_region t p v
  have hd (i j : Fin 3) (h : i≠j) : Disjoint (S i) (S j) := by
    apply Disjoint.preimage Prod.fst
    fin_cases i <;> fin_cases j <;> simp_all [region,Set.disjoint_left] <;> intro x hx hv <;>
      grind
  let K := fun i => finitize ((intensity d α).restrict (S i))
  let F := fun i (m : Measure (A d)) (a : ℝ) => pairCoefficientFactor α β t a B p v (K i m) i
  have mF (i : Fin 3) : Measurable (F i) := Measurable.of_eval fun a => measurable_pairCoefficientFactor (K i) α β t a B p v i
  apply ((iIndepFun_restrict_noise hN S hS (fun i j hij => by rw [(hd i j hij).inter_eq,measure_empty])).comp F mF).congr
  intro i
  filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN (hS i))] with ω hω
  change K i ((N ω).restrict (S i)) = (N ω).restrict (S i) at hω
  funext a
  change pairCoefficientFactor α β t a B p v (K i ((N ω).restrict (S i))) i = _
  rw [hω]
  exact factor_restrict α β t a B p v (N ω) i

end StablePAM
