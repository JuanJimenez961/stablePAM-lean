/-
The Mecke equation determines the law of the random measure.

Let `N` satisfy the Mecke equation with intensity `μ` under a probability measure `P`.
* `lintegral_count_mecke`: for pairwise disjoint sets `D i` and a set `T` of count vectors,
  `E[N(D j); (N(D i))_i ∈ T] = μ(D j) P((N(D i))_i + e_j ∈ T)`.
* `ae_count_nat`: if `μ(A) < ∞`, then `N(A)` is a natural number almost surely.
* `measure_count_eq`: for pairwise disjoint `D i` with `μ(D i) < ∞`,
  `P((N(D i))_i = n) = e^{-Σ μ(D i)} ∏_i μ(D i)^{n_i} / n_i!` (independent Poisson counts).
* `map_eq_of_satisfiesMecke`: if `μ` is σ-finite, two random measures that satisfy the Mecke
  equation with intensity `μ` have the same law on the space of measures.

This is the uniqueness half of Mecke's theorem (Last–Penrose, Theorem 4.1).
-/
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PoissonRM.Mecke

open MeasureTheory ENNReal Set Filter Function
open scoped Topology

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {N : Kernel Ω S} {P : Measure Ω} {μ : Measure S}

/-! ### Count vectors -/

/-- The count vector `(m(D i))_i` of a measure `m`. -/
def cnt {ι : Type*} (D : ι → Set S) (m : Measure S) : ι → ℝ≥0∞ := fun i => m (D i)

lemma measurable_cnt {ι : Type*} {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i)) :
    Measurable (cnt (ι := ι) D) :=
  Measurable.of_eval fun i => Measure.measurable_coe (hD i)

lemma measurable_cnt_kernel {ι : Type*} {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i)) :
    Measurable fun ω => cnt D (N ω) :=
  (measurable_cnt hD).comp N.measurable

lemma cnt_add_dirac {ι : Type*} [DecidableEq ι] {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise (Disjoint on D)) (m : Measure S) {j : ι} {p : S} (hp : p ∈ D j) :
    cnt D (m + Measure.dirac p) = cnt D m + Pi.single j 1 := by
  funext i
  simp only [cnt, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ (hD i)]
  by_cases hij : i = j
  · subst hij
    simp [hp]
  · have hpi : p ∉ D i := fun h => (hdisj hij).le_bot ⟨h, hp⟩
    simp [hpi, hij]

/-- **The Mecke equation for counts.** -/
theorem lintegral_count_mecke {ι : Type*} [DecidableEq ι] (hM : SatisfiesMecke N P μ)
    {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D))
    {T : Set (ι → ℝ≥0∞)} (hT : MeasurableSet T) (j : ι) :
    ∫⁻ ω, {ω | cnt D (N ω) ∈ T}.indicator (fun ω => N ω (D j)) ω ∂P
      = μ (D j) * P {ω | cnt D (N ω) + Pi.single j 1 ∈ T} := by
  obtain ⟨F, hF⟩ : ∃ F : S → Measure S → ℝ≥0∞, F = fun p m =>
      (D j).indicator (fun _ => 1) p * (cnt D ⁻¹' T).indicator (fun _ => 1) m := ⟨_, rfl⟩
  have hTm : MeasurableSet (cnt D ⁻¹' T) := measurable_cnt hD hT
  have hI1 : Measurable ((D j).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hD j)
  have hI2 : Measurable ((cnt D ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hTm
  have hNd : Measurable fun u : S × Ω => N u.2 + Measure.dirac u.1 :=
    (N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)
  have hF1 : Measurable fun u : S × Ω => F u.1 (N u.2) := by
    rw [hF]
    exact (hI1.comp measurable_fst).mul (hI2.comp (N.measurable.comp measurable_snd))
  have hF2 : Measurable fun u : S × Ω => F u.1 (N u.2 + Measure.dirac u.1) := by
    rw [hF]
    exact (hI1.comp measurable_fst).mul (hI2.comp hNd)
  have h := hM.mecke F hF1 hF2
  have hE : MeasurableSet {ω | cnt D (N ω) ∈ T} := measurable_cnt_kernel hD hT
  have hE' : MeasurableSet {ω | cnt D (N ω) + Pi.single j 1 ∈ T} :=
    ((measurable_cnt_kernel hD).add_const _) hT
  have hL : ∀ ω, ∫⁻ p, F p (N ω) ∂(N ω)
      = {ω | cnt D (N ω) ∈ T}.indicator (fun ω => N ω (D j)) ω := by
    intro ω
    rw [hF]
    simp only []
    rw [lintegral_mul_const _ hI1, lintegral_indicator (hD j), setLIntegral_const, one_mul]
    by_cases hω : cnt D (N ω) ∈ T
    · rw [indicator_of_mem (show N ω ∈ cnt D ⁻¹' T from hω),
        indicator_of_mem (show ω ∈ {ω | cnt D (N ω) ∈ T} from hω), mul_one]
    · rw [indicator_of_notMem (show N ω ∉ cnt D ⁻¹' T from hω),
        indicator_of_notMem (show ω ∉ {ω | cnt D (N ω) ∈ T} from hω), mul_zero]
  have hR : ∀ p, ∫⁻ ω, F p (N ω + Measure.dirac p) ∂P
      = (D j).indicator (fun _ => P {ω | cnt D (N ω) + Pi.single j 1 ∈ T}) p := by
    intro p
    rw [hF]
    simp only []
    by_cases hp : p ∈ D j
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      simp only [one_mul]
      rw [← lintegral_indicator_one hE']
      refine lintegral_congr fun ω => ?_
      by_cases hω : cnt D (N ω) + Pi.single j 1 ∈ T
      · rw [indicator_of_mem (show N ω + Measure.dirac p ∈ cnt D ⁻¹' T by
            simp only [mem_preimage]; rw [cnt_add_dirac hD hdisj _ hp]; exact hω),
          indicator_of_mem (show ω ∈ {ω | cnt D (N ω) + Pi.single j 1 ∈ T} from hω)]
        rfl
      · rw [indicator_of_notMem (show N ω + Measure.dirac p ∉ cnt D ⁻¹' T by
            simp only [mem_preimage]; rw [cnt_add_dirac hD hdisj _ hp]; exact hω),
          indicator_of_notMem (show ω ∉ {ω | cnt D (N ω) + Pi.single j 1 ∈ T} from hω)]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
      simp
  rw [lintegral_congr hL, lintegral_congr hR, lintegral_indicator_const (hD j), mul_comm] at h
  exact h

/-- The Mecke equation for one count: `E[N(A); N(A) ∈ T] = μ(A) P(N(A) + 1 ∈ T)`. -/
theorem lintegral_count_mecke_one (hM : SatisfiesMecke N P μ) {A : Set S} (hA : MeasurableSet A)
    {T : Set ℝ≥0∞} (hT : MeasurableSet T) :
    ∫⁻ ω, {ω | N ω A ∈ T}.indicator (fun ω => N ω A) ω ∂P = μ A * P {ω | N ω A + 1 ∈ T} := by
  have h := lintegral_count_mecke (ι := Unit) hM (D := fun _ => A) (fun _ => hA)
    (Subsingleton.pairwise) (T := (fun f : Unit → ℝ≥0∞ => f ()) ⁻¹' T)
    ((measurable_pi_apply ()) hT) ()
  simpa [cnt] using h

/-- `E[N(A)] = μ(A) P(Ω)`. -/
theorem lintegral_count (hM : SatisfiesMecke N P μ) {A : Set S} (hA : MeasurableSet A) :
    ∫⁻ ω, N ω A ∂P = μ A * P univ := by
  have h := lintegral_count_mecke_one hM hA (T := univ) MeasurableSet.univ
  simpa using h

lemma ae_count_lt_top [IsFiniteMeasure P] (hM : SatisfiesMecke N P μ) {A : Set S}
    (hA : MeasurableSet A) (hμ : μ A ≠ ∞) : ∀ᵐ ω ∂P, N ω A < ∞ := by
  refine ae_lt_top (N.measurable_coe hA) ?_
  rw [lintegral_count hM hA]
  exact ENNReal.mul_ne_top hμ (measure_ne_top P univ)

lemma exists_nat_of_forall_notMem_Ioo {x : ℝ≥0∞} (hx : x ≠ ∞)
    (h : ∀ k : ℕ, x ∉ Ioo (k : ℝ≥0∞) (k + 1)) : ∃ n : ℕ, x = n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊x.toReal⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ≥0∞) ≤ x := by
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hn ▸ Nat.floor_le ENNReal.toReal_nonneg)
  have h2 : x < n + 1 := by
    rw [← ENNReal.ofReal_toReal hx]
    have h3 : x.toReal < n + 1 := hn ▸ Nat.lt_floor_add_one x.toReal
    have h4 : ENNReal.ofReal x.toReal < ENNReal.ofReal ((n : ℝ) + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h3
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at h4
    exact h4
  rcases h1.lt_or_eq with h5 | h5
  · exact absurd ⟨h5, h2⟩ (h n)
  · exact ⟨n, h5.symm⟩

/-- **Integer counts.**  If `μ(A) < ∞`, then `N(A)` is a natural number almost surely. -/
theorem ae_count_nat [IsFiniteMeasure P] (hM : SatisfiesMecke N P μ) {A : Set S}
    (hA : MeasurableSet A) (hμ : μ A ≠ ∞) : ∀ᵐ ω ∂P, ∃ n : ℕ, N ω A = n := by
  have hNA : Measurable fun ω => N ω A := N.measurable_coe hA
  have hk : ∀ k : ℕ, P {ω | N ω A ∈ Ioo (k : ℝ≥0∞) (k + 1)} = 0 := by
    intro k
    induction k with
    | zero =>
      have h := lintegral_count_mecke_one hM hA (T := Ioo ((0 : ℕ) : ℝ≥0∞) ((0 : ℕ) + 1))
        measurableSet_Ioo
      have he : {ω | N ω A + 1 ∈ Ioo ((0 : ℕ) : ℝ≥0∞) ((0 : ℕ) + 1)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_Ioo, Nat.cast_zero, zero_add, mem_empty_iff_false,
          iff_false, not_and, not_lt]
        intro _
        exact le_add_self
      rw [he, measure_empty, mul_zero] at h
      have hmeas : Measurable ({ω | N ω A ∈ Ioo ((0 : ℕ) : ℝ≥0∞) ((0 : ℕ) + 1)}.indicator
          fun ω => N ω A) := hNA.indicator (hNA measurableSet_Ioo)
      have hae := (lintegral_eq_zero_iff hmeas).mp h
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hae] with ω hω hmem
      have hω' : N ω A = 0 := by
        have := hω
        simp only [Pi.zero_apply, Set.indicator_apply_eq_zero] at this
        exact this hmem
      exact (ne_of_gt hmem.1) (by rw [hω']; simp)
    | succ k ih =>
      have h := lintegral_count_mecke_one hM hA (T := Ioo ((k + 1 : ℕ) : ℝ≥0∞) ((k + 1 : ℕ) + 1))
        measurableSet_Ioo
      have he : {ω | N ω A + 1 ∈ Ioo ((k + 1 : ℕ) : ℝ≥0∞) ((k + 1 : ℕ) + 1)}
          = {ω | N ω A ∈ Ioo (k : ℝ≥0∞) (k + 1)} := by
        ext ω
        simp only [mem_ofPred_eq, mem_Ioo, Nat.cast_succ]
        rw [ENNReal.add_lt_add_iff_right ENNReal.one_ne_top,
          ENNReal.add_lt_add_iff_right ENNReal.one_ne_top]
      rw [he, ih, mul_zero] at h
      have hmeas : Measurable ({ω | N ω A ∈ Ioo ((k + 1 : ℕ) : ℝ≥0∞) ((k + 1 : ℕ) + 1)}.indicator
          fun ω => N ω A) := hNA.indicator (hNA measurableSet_Ioo)
      have hae := (lintegral_eq_zero_iff hmeas).mp h
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hae] with ω hω hmem
      have hω' : N ω A = 0 := by
        have := hω
        simp only [Pi.zero_apply, Set.indicator_apply_eq_zero] at this
        exact this hmem
      exact (ne_of_gt (lt_of_le_of_lt zero_le hmem.1)) hω'
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, N ω A ∉ Ioo (k : ℝ≥0∞) (k + 1) :=
    ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp (hk k)
  filter_upwards [hall, ae_count_lt_top hM hA hμ] with ω h1 h2
  exact exists_nat_of_forall_notMem_Ioo h2.ne h1

/-! ### The joint law of the counts on disjoint sets -/

section Pmf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The count vector `n`, with values in `[0,∞]`. -/
def val (n : ι → ℕ) : ι → ℝ≥0∞ := fun i => (n i : ℝ≥0∞)

omit [Fintype ι] [DecidableEq ι] in
lemma val_injective : Injective (val (ι := ι)) := fun n n' h => by
  funext i
  have h1 := congrFun h i
  simp only [val] at h1
  exact_mod_cast h1

/-- The weight `∏_i μ(D i)^{n_i} / n_i!`. -/
noncomputable def pw (μ : Measure S) (D : ι → Set S) (n : ι → ℕ) : ℝ≥0∞ :=
  ∏ i, μ (D i) ^ n i * ((n i).factorial : ℝ≥0∞)⁻¹

omit [DecidableEq ι] in
lemma measurableSet_count_eq {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i)) (n : ι → ℕ) :
    MeasurableSet {ω | cnt D (N ω) = val n} :=
  measurable_cnt_kernel hD (measurableSet_singleton _)

lemma measure_count_recursion (hM : SatisfiesMecke N P μ) {D : ι → Set S}
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D)) (n : ι → ℕ) (j : ι) :
    (n j : ℝ≥0∞) * P {ω | cnt D (N ω) = val n}
      = μ (D j) * P {ω | cnt D (N ω) + Pi.single j 1 = val n} := by
  have h := lintegral_count_mecke hM hD hdisj (T := {val n}) (measurableSet_singleton _) j
  have hE := measurableSet_count_eq (N := N) hD n
  have e : ∀ ω, {ω | cnt D (N ω) ∈ ({val n} : Set (ι → ℝ≥0∞))}.indicator (fun ω => N ω (D j)) ω
      = {ω | cnt D (N ω) = val n}.indicator (fun _ => (n j : ℝ≥0∞)) ω := by
    intro ω
    by_cases hω : cnt D (N ω) = val n
    · rw [indicator_of_mem (show ω ∈ {ω | cnt D (N ω) ∈ ({val n} : Set (ι → ℝ≥0∞))} from hω),
        indicator_of_mem (show ω ∈ {ω | cnt D (N ω) = val n} from hω)]
      exact congrFun hω j
    · rw [indicator_of_notMem (show ω ∉ {ω | cnt D (N ω) ∈ ({val n} : Set (ι → ℝ≥0∞))} from hω),
        indicator_of_notMem (show ω ∉ {ω | cnt D (N ω) = val n} from hω)]
  rw [lintegral_congr e, lintegral_indicator_const hE] at h
  simpa using h

omit [Fintype ι] in
lemma count_event_succ {D : ι → Set S} (n : ι → ℕ) {j : ι} {m : ℕ} (hj : n j = m + 1) :
    {ω | cnt D (N ω) + Pi.single j 1 = val n}
      = {ω | cnt D (N ω) = val (update n j m)} := by
  ext ω
  simp only [mem_ofPred_eq, funext_iff, Pi.add_apply, val]
  refine forall_congr' fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, update_self, hj, Nat.cast_succ]
    exact ENNReal.add_left_inj ENNReal.one_ne_top
  · rw [Pi.single_eq_of_ne hij, add_zero, update_of_ne hij]

omit [Fintype ι] in
lemma count_event_zero {D : ι → Set S} (n : ι → ℕ) {j : ι} (hj : n j = 0) :
    {ω | cnt D (N ω) + Pi.single j 1 = val n} = ∅ := by
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  have h1 := congrFun h j
  simp only [Pi.add_apply, Pi.single_eq_same, val, hj, Nat.cast_zero] at h1
  exact absurd h1 (by simp)

/-- `P((N(D i))_i = n) = P((N(D i))_i = 0) ∏_i μ(D i)^{n_i} / n_i!`. -/
theorem measure_count_eq_mul (hM : SatisfiesMecke N P μ) {D : ι → Set S}
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D)) (n : ι → ℕ) :
    P {ω | cnt D (N ω) = val n} = P {ω | cnt D (N ω) = val 0} * pw μ D n := by
  suffices H : ∀ s : ℕ, ∀ n : ι → ℕ, ∑ i, n i = s →
      P {ω | cnt D (N ω) = val n} = P {ω | cnt D (N ω) = val 0} * pw μ D n from H _ n rfl
  intro s
  induction s with
  | zero =>
    intro n hn
    have h0 : n = 0 := funext fun i => (Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i)
    subst h0
    simp [pw]
  | succ s ih =>
    intro n hn
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hn
    obtain ⟨m, hm⟩ : ∃ m, n j = m + 1 := Nat.exists_eq_succ_of_ne_zero hj
    have hsum : ∑ i, update n j m i = s := by
      have h1 := Finset.sum_update_of_mem (Finset.mem_univ j) n m
      have h2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) n
      rw [h1]
      omega
    have hrec := measure_count_recursion hM hD hdisj n j
    rw [count_event_succ n hm, ih _ hsum] at hrec
    have hc0 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hct : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [hm] at hrec
    refine (ENNReal.mul_right_inj hc0 hct).mp (hrec.trans ?_)
    -- the weights
    obtain ⟨R, hR⟩ : ∃ R, R = ∏ i ∈ Finset.univ \ {j}, μ (D i) ^ n i * ((n i).factorial : ℝ≥0∞)⁻¹ :=
      ⟨_, rfl⟩
    have hw : pw μ D n = μ (D j) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ≥0∞)⁻¹ * R := by
      rw [pw, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j), hm, hR]
    have hw' : pw μ D (update n j m) = μ (D j) ^ m * ((m.factorial : ℕ) : ℝ≥0∞)⁻¹ * R := by
      rw [pw, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j), update_self, hR]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := by simpa using hi
      rw [update_of_ne hij]
    have hfac : (((m + 1).factorial : ℕ) : ℝ≥0∞)⁻¹
        = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((m.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    have hinv : ((m + 1 : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hc0 hct
    rw [hw, hw', hfac]
    calc μ (D j) * (P {ω | cnt D (N ω) = val 0}
          * (μ (D j) ^ m * ((m.factorial : ℕ) : ℝ≥0∞)⁻¹ * R))
        = ((m + 1 : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (μ (D j) * (P {ω | cnt D (N ω) = val 0}
          * (μ (D j) ^ m * ((m.factorial : ℕ) : ℝ≥0∞)⁻¹ * R))) := by rw [hinv, one_mul]
      _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma count_event_pairwise_disjoint {D : ι → Set S} :
    Pairwise (Disjoint on fun n : ι → ℕ => {ω | cnt D (N ω) = val n}) := by
  intro n n' hnn'
  refine Set.disjoint_left.mpr fun ω h h' => hnn' (val_injective ?_)
  exact (show cnt D (N ω) = val n from h).symm.trans h'

end Pmf

/-- `∑_k x^k / k! = e^x` in `[0,∞]`, for `x < ∞`. -/
lemma tsum_pow_mul_inv_factorial {x : ℝ≥0∞} (hx : x ≠ ∞) :
    ∑' k : ℕ, x ^ k * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp x.toReal) := by
  have hs := Real.summable_pow_div_factorial x.toReal
  have hsum := NormedSpace.expSeries_div_hasSum_exp x.toReal
  rw [← Real.exp_eq_exp_ℝ] at hsum
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  refine tsum_congr fun k => ?_
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx, ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- **Void probability.**  If `μ(A) < ∞`, then `P(N(A) = 0) = e^{-μ(A)}`. -/
theorem measure_count_eq_zero [IsProbabilityMeasure P] (hM : SatisfiesMecke N P μ) {A : Set S}
    (hA : MeasurableSet A) (hμ : μ A ≠ ∞) :
    P {ω | N ω A = 0} = ENNReal.ofReal (Real.exp (-(μ A).toReal)) := by
  have hNA : Measurable fun ω => N ω A := N.measurable_coe hA
  have hE : ∀ k : ℕ, {ω | cnt (fun _ : Unit => A) (N ω) = val (fun _ => k)} = {ω | N ω A = k} := by
    intro k
    ext ω
    simp only [mem_ofPred_eq, funext_iff, cnt, val, forall_const]
  have hrec : ∀ k : ℕ, P {ω | N ω A = k}
      = P {ω | N ω A = 0} * (μ A ^ k * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹) := by
    intro k
    have h := measure_count_eq_mul (ι := Unit) hM (D := fun _ => A) (fun _ => hA)
      Subsingleton.pairwise (fun _ => k)
    have h0 : (0 : Unit → ℕ) = fun _ => 0 := rfl
    rw [hE k, h0, hE 0] at h
    simpa [pw] using h
  have hdisj : Pairwise (Disjoint on fun k : ℕ => {ω | N ω A = k}) := by
    intro k k' hk
    refine Set.disjoint_left.mpr fun ω h h' => hk ?_
    have : (k : ℝ≥0∞) = k' := (show N ω A = k from h).symm.trans h'
    exact_mod_cast this
  have hU : P (⋃ k : ℕ, {ω | N ω A = k}) = 1 := by
    have hm : MeasurableSet (⋃ k : ℕ, {ω | N ω A = (k : ℝ≥0∞)}) :=
      MeasurableSet.iUnion fun k => hNA (measurableSet_singleton _)
    refine (prob_compl_eq_zero_iff hm).mp (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [ae_count_nat hM hA hμ] with ω ⟨n, hn⟩ h
    exact h (mem_iUnion.mpr ⟨n, hn⟩)
  rw [measure_iUnion hdisj fun k => hNA (measurableSet_singleton _)] at hU
  simp_rw [hrec] at hU
  rw [ENNReal.tsum_mul_left, tsum_pow_mul_inv_factorial hμ] at hU
  rw [ENNReal.eq_inv_of_mul_eq_one_left hU, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    Real.exp_neg]

section Law

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Joint law of the counts.**  For pairwise disjoint `D i` with `μ(D i) < ∞`,
`P((N(D i))_i = n) = e^{-μ(⋃ D i)} ∏_i μ(D i)^{n_i} / n_i!`. -/
theorem measure_count_eq [IsProbabilityMeasure P] (hM : SatisfiesMecke N P μ)
    {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D))
    (hμ : ∀ i, μ (D i) ≠ ∞) (n : ι → ℕ) :
    P {ω | cnt D (N ω) = val n}
      = ENNReal.ofReal (Real.exp (-(μ (⋃ i, D i)).toReal)) * pw μ D n := by
  rw [measure_count_eq_mul hM hD hdisj n]
  congr 1
  have hU : MeasurableSet (⋃ i, D i) := MeasurableSet.iUnion hD
  have hμU : μ (⋃ i, D i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => hμ i) (measure_iUnion_fintype_le μ D)
  rw [← measure_count_eq_zero hM hU hμU]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, funext_iff, cnt, val, Pi.zero_apply, Nat.cast_zero]
  exact measure_iUnion_null_iff.symm

/-- **Law of the count vector.**  For pairwise disjoint `D i` with `μ(D i) < ∞` and a measurable
set `T` of vectors, `P((N(D i))_i ∈ T)` is given by the Poisson weights; it depends on `μ` only. -/
theorem measure_count_mem [IsProbabilityMeasure P] (hM : SatisfiesMecke N P μ)
    {D : ι → Set S} (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D))
    (hμ : ∀ i, μ (D i) ≠ ∞) {T : Set (ι → ℝ≥0∞)} (hT : MeasurableSet T) :
    P {ω | cnt D (N ω) ∈ T}
      = ∑' n : ι → ℕ, (val ⁻¹' T).indicator
          (fun n => ENNReal.ofReal (Real.exp (-(μ (⋃ i, D i)).toReal)) * pw μ D n) n := by
  classical
  have hEm : ∀ n, MeasurableSet {ω | cnt D (N ω) = val n} := measurableSet_count_eq hD
  have hgood : P (⋃ n : ι → ℕ, {ω | cnt D (N ω) = val n})ᶜ = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    have hall : ∀ᵐ ω ∂P, ∀ i, ∃ k : ℕ, N ω (D i) = k :=
      ae_all_iff.mpr fun i => ae_count_nat hM (hD i) (hμ i)
    filter_upwards [hall] with ω hω h
    choose n hn using hω
    exact h (mem_iUnion.mpr ⟨n, funext hn⟩)
  have hTm : MeasurableSet {ω | cnt D (N ω) ∈ T} := measurable_cnt_kernel hD hT
  rw [← measure_inter_conull hgood, inter_iUnion]
  have e : ∀ n : ι → ℕ, {ω | cnt D (N ω) ∈ T} ∩ {ω | cnt D (N ω) = val n}
      = if val n ∈ T then {ω | cnt D (N ω) = val n} else ∅ := by
    intro n
    split_ifs with h
    · exact inter_eq_right.mpr fun ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢
        rw [hω]
        exact h
    · ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      rw [h2] at h1
      exact h h1
  rw [measure_iUnion (fun n n' hnn' => ((count_event_pairwise_disjoint hnn').mono
    inter_subset_right inter_subset_right)) fun n => hTm.inter (hEm n)]
  refine tsum_congr fun n => ?_
  rw [e n]
  by_cases h : val n ∈ T
  · rw [ite_eq_left h, indicator_of_mem (show n ∈ val ⁻¹' T from h), measure_count_eq hM hD hdisj hμ n]
  · rw [ite_eq_right h, indicator_of_notMem (show n ∉ val ⁻¹' T from h), measure_empty]

end Law

/-! ### Arbitrary sets: reduction to disjoint atoms -/

section Atoms

variable {k : ℕ}

/-- The atoms `⋂_i (A i or (A i)ᶜ)` of the sets `A i`, except the atom outside all `A i`. -/
def atomIdx (k : ℕ) : Type := {σ : Fin k → Bool // ∃ i, σ i = true}

noncomputable instance : Fintype (atomIdx k) := by
  unfold atomIdx
  classical
  infer_instance

noncomputable instance : DecidableEq (atomIdx k) := by
  unfold atomIdx
  classical
  infer_instance

/-- The atom `⋂_i (A i if σ i, else (A i)ᶜ)`. -/
def atom (A : Fin k → Set S) (σ : atomIdx k) : Set S :=
  ⋂ i, if σ.1 i then A i else (A i)ᶜ

lemma measurableSet_atom {A : Fin k → Set S} (hA : ∀ i, MeasurableSet (A i)) (σ : atomIdx k) :
    MeasurableSet (atom A σ) :=
  MeasurableSet.iInter fun i => by
    by_cases h : σ.1 i
    · simp only [h, ↓reduceIte]
      exact hA i
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact (hA i).compl

omit [MeasurableSpace S] in
lemma atom_subset {A : Fin k → Set S} {σ : atomIdx k} {i : Fin k} (h : σ.1 i = true) :
    atom A σ ⊆ A i := fun x hx => by
  have := mem_iInter.mp hx i
  simpa [h] using this

omit [MeasurableSpace S] in
lemma pairwise_disjoint_atom (A : Fin k → Set S) : Pairwise (Disjoint on atom A) := by
  intro σ τ hστ
  obtain ⟨j, hj⟩ : ∃ j, σ.1 j ≠ τ.1 j := by
    by_contra hc
    push Not at hc
    exact hστ (Subtype.ext (funext hc))
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have h1 := mem_iInter.mp hx j
  have h2 := mem_iInter.mp hx' j
  cases hσ : σ.1 j <;> cases hτ : τ.1 j <;> simp_all

omit [MeasurableSpace S] in
lemma eq_biUnion_atom (A : Fin k → Set S) (i : Fin k) :
    A i = ⋃ σ ∈ Finset.univ.filter (fun σ : atomIdx k => σ.1 i = true), atom A σ := by
  classical
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hx
    refine ⟨⟨fun j => decide (x ∈ A j), i, by simp [hx]⟩, by simp [hx], ?_⟩
    refine mem_iInter.mpr fun j => ?_
    by_cases h : x ∈ A j <;> simp [h]
  · rintro ⟨σ, hσ, hx⟩
    exact atom_subset hσ hx

/-- The counts of the `A i` are sums of the counts of the atoms. -/
lemma cnt_eq_sum_atom {A : Fin k → Set S} (hA : ∀ i, MeasurableSet (A i)) (m : Measure S) :
    cnt A m = fun i => ∑ σ ∈ Finset.univ.filter (fun σ : atomIdx k => σ.1 i = true),
      cnt (atom A) m σ := by
  funext i
  simp only [cnt]
  conv_lhs => rw [eq_biUnion_atom A i]
  exact measure_biUnion_finset (fun σ _ τ _ h => pairwise_disjoint_atom A h)
    fun σ _ => measurableSet_atom hA σ

/-- **The law of finitely many counts depends on `μ` only.** -/
theorem measure_cnt_mem_eq {Ω' : Type*} [MeasurableSpace Ω'] {N' : Kernel Ω' S}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hM : SatisfiesMecke N P μ) (hM' : SatisfiesMecke N' P' μ) {A : Fin k → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hμ : ∀ i, μ (A i) ≠ ∞) {B : Set (Fin k → ℝ≥0∞)}
    (hB : MeasurableSet B) :
    P {ω | cnt A (N ω) ∈ B} = P' {ω | cnt A (N' ω) ∈ B} := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : (atomIdx k → ℝ≥0∞) → Fin k → ℝ≥0∞, L = fun g i =>
      ∑ σ ∈ Finset.univ.filter (fun σ : atomIdx k => σ.1 i = true), g σ := ⟨_, rfl⟩
  have hLm : Measurable L := by
    rw [hL]
    exact Measurable.of_eval fun i => Finset.measurable_sum _ fun σ _ => measurable_pi_apply σ
  have hDm := measurableSet_atom hA
  have hDμ : ∀ σ, μ (atom A σ) ≠ ∞ := fun σ =>
    ne_top_of_le_ne_top (hμ σ.2.choose) (measure_mono (atom_subset σ.2.choose_spec))
  have e : ∀ m : Measure S, cnt A m ∈ B ↔ cnt (atom A) m ∈ L ⁻¹' B := by
    intro m
    rw [mem_preimage, cnt_eq_sum_atom hA, hL]
  have e1 : {ω | cnt A (N ω) ∈ B} = {ω | cnt (atom A) (N ω) ∈ L ⁻¹' B} := by
    ext ω
    exact e (N ω)
  have e2 : {ω | cnt A (N' ω) ∈ B} = {ω | cnt (atom A) (N' ω) ∈ L ⁻¹' B} := by
    ext ω
    exact e (N' ω)
  rw [e1, e2,
    measure_count_mem hM hDm (pairwise_disjoint_atom A) hDμ (hLm hB),
    measure_count_mem hM' hDm (pairwise_disjoint_atom A) hDμ (hLm hB)]

end Atoms

/-! ### Uniqueness of the law -/

/-- The sets `{m : (m(A i))_i ∈ B}`, with `μ(A i) < ∞`. -/
def countSets (μ : Measure S) : Set (Set (Measure S)) :=
  {T | ∃ (k : ℕ) (A : Fin k → Set S) (B : Set (Fin k → ℝ≥0∞)), (∀ i, MeasurableSet (A i)) ∧
    (∀ i, μ (A i) ≠ ∞) ∧ MeasurableSet B ∧ T = cnt A ⁻¹' B}

lemma isPiSystem_countSets (μ : Measure S) : IsPiSystem (countSets μ) := by
  rintro _ ⟨k₁, A₁, B₁, hA₁, hμ₁, hB₁, rfl⟩ _ ⟨k₂, A₂, B₂, hA₂, hμ₂, hB₂, rfl⟩ _
  refine ⟨k₁ + k₂, Fin.append A₁ A₂,
    {g | (fun i => g (Fin.castAdd k₂ i)) ∈ B₁ ∧ (fun i => g (Fin.natAdd k₁ i)) ∈ B₂},
    fun i => ?_, fun i => ?_, ?_, ?_⟩
  · refine Fin.addCases (motive := fun i => MeasurableSet (Fin.append A₁ A₂ i)) (fun i => ?_)
      (fun i => ?_) i
    · rw [Fin.append_left]
      exact hA₁ i
    · rw [Fin.append_right]
      exact hA₂ i
  · refine Fin.addCases (motive := fun i => μ (Fin.append A₁ A₂ i) ≠ ∞) (fun i => ?_)
      (fun i => ?_) i
    · rw [Fin.append_left]
      exact hμ₁ i
    · rw [Fin.append_right]
      exact hμ₂ i
  · exact ((Measurable.of_eval fun i => measurable_pi_apply _) hB₁).inter
      ((Measurable.of_eval fun i => measurable_pi_apply _) hB₂)
  · ext m
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, cnt, Fin.append_left, Fin.append_right]
    rfl

lemma measurableSpace_eq_generateFrom_countSets (μ : Measure S) [SigmaFinite μ] :
    (Measure.instMeasurableSpace : MeasurableSpace (Measure S))
      = MeasurableSpace.generateFrom (countSets μ) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup₂_le fun s hs => ?_
    have hE : ∀ n, @Measurable _ _ (MeasurableSpace.generateFrom (countSets μ)) _
        (fun m : Measure S => m (s ∩ spanningSets μ n)) := by
      intro n t ht
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ => s ∩ spanningSets μ n, (fun g => g 0) ⁻¹' t, fun _ =>
          hs.inter (measurableSet_spanningSets μ n), fun _ =>
          ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne
            (measure_mono inter_subset_right), (measurable_pi_apply 0) ht, ?_⟩
      ext m
      rfl
    have he : (fun m : Measure S => m s) = fun m => ⨆ n, m (s ∩ spanningSets μ n) := by
      funext m
      rw [← Monotone.measure_iUnion fun i j hij =>
        inter_subset_inter_right s (monotone_spanningSets μ hij), ← inter_iUnion,
        iUnion_spanningSets, inter_univ]
    have hmeas : @Measurable _ _ (MeasurableSpace.generateFrom (countSets μ)) _
        (fun m : Measure S => m s) := by
      rw [he]
      exact Measurable.iSup hE
    rw [← BorelSpace.measurable_eq]
    exact hmeas.comap_le
  · rintro _ ⟨k, A, B, hA, -, hB, rfl⟩
    exact measurable_cnt hA hB

/-- **Uniqueness of the law (Mecke's theorem, uniqueness part).**  Two random measures that
satisfy the Mecke equation with the same σ-finite intensity have the same law on the space of
measures. -/
theorem map_eq_of_satisfiesMecke [SigmaFinite μ] {Ω' : Type*} [MeasurableSpace Ω']
    {N' : Kernel Ω' S} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hM : SatisfiesMecke N P μ) (hM' : SatisfiesMecke N' P' μ) :
    P.map (fun ω => N ω) = P'.map (fun ω => N' ω) := by
  refine ext_of_generate_finite (countSets μ) (measurableSpace_eq_generateFrom_countSets μ)
    (isPiSystem_countSets μ) ?_ ?_
  · rintro _ ⟨k, A, B, hA, hμ, hB, rfl⟩
    rw [Measure.map_apply N.measurable (measurable_cnt hA hB),
      Measure.map_apply N'.measurable (measurable_cnt hA hB)]
    exact measure_cnt_mem_eq hM hM' hA hμ hB
  · rw [Measure.map_apply N.measurable MeasurableSet.univ,
      Measure.map_apply N'.measurable MeasurableSet.univ]
    simp

end ProbabilityTheory

#print axioms ProbabilityTheory.measure_count_eq
#print axioms ProbabilityTheory.map_eq_of_satisfiesMecke
