/-
The small marks in the mild equation (1.7).

For `α < p < p' < 2` write, for a configuration `m` of large atoms (marks `> 1`),

    Ψ_r(m) = ∫_0^t ∫ ρ_{t−s}(x−y)^r M_r(m)(s,y) dy ds,   r ∈ {p, p'},

with `M_r` the conditional moment functional of `Conditional.lean`.  Under the hypothesis
that `Ψ_p(N_>)` and `Ψ_{p'}(N_>)` are finite almost surely, `J(H_{≤1}) → 0` in probability as
`a ↓ 0` (`tendstoInMeasure_compInt_Hsmall`), where `H_{≤1}` is the integrand
`ρ_{t−s}(x−y) β z 1_{a<z≤1} (u − u_{(a,∞)})(s,y)`.

Proof.  On the event `{Ψ_p(N_>) ≤ n, Ψ_{p'}(N_>) ≤ n}` (a function of the large atoms) the
measure `1_{event} dP` keeps the Mecke equation for the atoms with marks `≤ 1`, so the `Lᵖ`
inequality gives `E[1_{event} |J|^p] ≤ C κₚ ∫∫ ρ^p E[1_{event} |u − u_{(a,∞)}|^p]`.  Dominated
convergence in `(s,y)`: the bound `2^p ρ^p E[1_{event} M_p(N_>)]` has integral `≤ 2^p n`, and
`E[1_{event} |u − u_{(a,∞)}|^p] → 0` for almost every `(s,y)` by interpolation between
`E|u − u_{(a,∞)}| → 0` and the bound `E[1_{event} |u − u_{(a,∞)}|^{p'}] ≤ 2^{p'} E[1_{event} M_{p'}]`,
finite for almost every `(s,y)`.
-/
import StablePAM.Solution.MildEq

open MeasureTheory ProbabilityTheory ENNReal Set Filter Function
open scoped Topology

namespace StablePAM

attribute [local irreducible] cutoffSolTop

section Interp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Interpolation: `∫ D^p ≤ (∫ D)^{(p'−p)/(p'−1)} (∫ D^{p'})^{(p−1)/(p'−1)}`, `1 < p < p'`. -/
lemma lintegral_rpow_interp (ν : Measure Ω) {D : Ω → ℝ≥0∞} (hD : Measurable D) {p p' : ℝ}
    (hp1 : 1 < p) (hpp : p < p') :
    ∫⁻ ω, D ω ^ p ∂ν
      ≤ (∫⁻ ω, D ω ∂ν) ^ ((p' - p) / (p' - 1)) * (∫⁻ ω, D ω ^ p' ∂ν) ^ ((p - 1) / (p' - 1)) := by
  have hA : 0 < p' - 1 := by linarith
  have hB : 0 < p' - p := by linarith
  have hC : 0 < p - 1 := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p' - p) / (p' - 1) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ (div_pos hB hA).le
  have he1 : e < 1 := he ▸ (div_lt_one hA).mpr (by linarith)
  have hg0 : 0 ≤ p - e := by linarith
  have hpq : ((p' - 1) / (p' - p)).HolderConjugate ((p' - 1) / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hB).mpr (by linarith), ?_⟩
    rw [inv_div, inv_div]
    field_simp
    ring
  have hf : Measurable fun ω => D ω ^ e := hD.pow_const _
  have hg : Measurable fun ω => D ω ^ (p - e) := hD.pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable hg.aemeasurable
  have k1 : ∀ ω, D ω ^ e * D ω ^ (p - e) = D ω ^ p := fun ω => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ he0 hg0]
    congr 1
    ring
  have k2 : ∀ ω, (D ω ^ e) ^ ((p' - 1) / (p' - p)) = D ω := fun ω => by
    rw [← ENNReal.rpow_mul]
    have : e * ((p' - 1) / (p' - p)) = 1 := by
      rw [he]
      field_simp
    rw [this, ENNReal.rpow_one]
  have k3 : ∀ ω, (D ω ^ (p - e)) ^ ((p' - 1) / (p - 1)) = D ω ^ p' := fun ω => by
    rw [← ENNReal.rpow_mul]
    congr 1
    rw [he]
    field_simp
    ring
  simp only [Pi.mul_apply, k1, k2, k3, one_div_div] at h
  exact h

end Interp

variable {d : ℕ}

lemma heat_ne_zero {t : ℝ} (ht : 0 < t) (x y : Fin d → ℝ) : heat t x y ≠ 0 := by
  unfold heat
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  refine Finset.prod_pos fun i _ => ?_
  unfold heat1
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht)))
    (Real.exp_pos _)

lemma heat_ne_top (t : ℝ) (x y : Fin d → ℝ) : heat t x y ≠ ∞ := ENNReal.ofReal_ne_top

lemma measurable_condMoment_kernel {A : Type*} [MeasurableSpace A]
    (κ : Kernel A (Atom (Fin d → ℝ))) [IsSFiniteKernel κ] (α β r : ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × A => condMoment α β r (κ u.2) u.1 := by
  unfold condMoment
  exact Measurable.iSup fun K => measurable_BK_kernel heat (weightAll β) 0
    (fun _ => (1 : ℝ≥0∞)) (lam := (volume : Measure (Fin d → ℝ))) measurable_heat
    (measurable_weightAll β) measurable_const (massTop α β 1) (r - 1) (condKappa α β r) κ K

/-- `Ψ_r(m) = ∫_0^t ∫ ρ_{t−s}(x−y)^r M_r(m)(s,y) dy ds`. -/
noncomputable def Psi (α β r : ℝ) (q : ℝ × (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) :
    ℝ≥0∞ :=
  ∫⁻ s in Ioo 0 q.1, ∫⁻ y, heat (q.1 - s) q.2 y ^ r * condMoment α β r m (s, y)

lemma measurable_heat_pow (r : ℝ) (q : ℝ × (Fin d → ℝ)) {A : Type*} [MeasurableSpace A] :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × A => heat (q.1 - u.1.1) q.2 u.1.2 ^ r :=
  (measurable_heat_comp (f := fun u : (ℝ × (Fin d → ℝ)) × A => q.1 - u.1.1)
    (g := fun _ => q.2) (h := fun u => u.1.2) (by fun_prop) measurable_const
    (by fun_prop)).pow_const r

lemma measurable_iter {A : Type*} [MeasurableSpace A] {G : (ℝ × (Fin d → ℝ)) × A → ℝ≥0∞}
    (hG : Measurable G) (T : ℝ) :
    Measurable fun a : A => ∫⁻ s in Ioo 0 T, ∫⁻ y, G ((s, y), a) := by
  have h : Measurable fun u : (A × ℝ) × (Fin d → ℝ) => G ((u.1.2, u.2), u.1.1) :=
    hG.comp (by fun_prop)
  exact (h.lintegral_prod_right').lintegral_prod_right'

lemma measurable_Psi_kernel {A : Type*} [MeasurableSpace A] (κ : Kernel A (Atom (Fin d → ℝ)))
    [IsSFiniteKernel κ] (α β r : ℝ) (q : ℝ × (Fin d → ℝ)) :
    Measurable fun a : A => Psi α β r q (κ a) :=
  measurable_iter ((measurable_heat_pow r q).mul (measurable_condMoment_kernel κ α β r)) q.1

/-- The event `{Ψ_p ≤ n, Ψ_{p'} ≤ n}` at the finitized configuration, as a function. -/
noncomputable def evt (α β p p' : ℝ) (q : ℝ × (Fin d → ℝ)) (n : ℕ)
    (m : Measure (Atom (Fin d → ℝ))) : ℝ≥0∞ :=
  if Psi α β p q (finitize (intensity d α) m) ≤ n ∧ Psi α β p' q (finitize (intensity d α) m) ≤ n
  then 1 else 0

lemma measurable_evt (α β p p' : ℝ) (q : ℝ × (Fin d → ℝ)) (n : ℕ) :
    Measurable (evt α β p p' q n) := by
  unfold evt
  have h1 := measurable_Psi_kernel (finitize (intensity d α)) α β p q
  have h2 := measurable_Psi_kernel (finitize (intensity d α)) α β p' q
  exact Measurable.ite ((measurableSet_le h1 measurable_const).inter
    (measurableSet_le h2 measurable_const)) measurable_const measurable_const

lemma evt_le_one (α β p p' : ℝ) (q : ℝ × (Fin d → ℝ)) (n : ℕ) (m : Measure (Atom (Fin d → ℝ))) :
    evt α β p p' q n m ≤ 1 := by
  unfold evt
  split_ifs
  · exact le_rfl
  · exact zero_le

lemma evt_mono (α β p p' : ℝ) (q : ℝ × (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) :
    Monotone fun n : ℕ => evt α β p p' q n m := by
  intro n n' hnn
  simp only [evt]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have hc : (n : ℝ≥0∞) ≤ n' := Nat.cast_le.mpr hnn
    exact h2 ⟨h1.1.trans hc, h1.2.trans hc⟩
  · exact zero_le
  · exact le_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

omit [IsSFiniteKernel N] in
/-- Almost surely the large atoms are not changed by finitization. -/
lemma ae_finitize_restrict (hM : SatisfiesMecke N P (intensity d α)) (A : Set (Atom (Fin d → ℝ))) :
    ∀ᵐ ω ∂P, finitize (intensity d α) ((N ω).restrict A) = (N ω).restrict A := by
  have h : ∀ᵐ ω ∂P, ∀ n, N ω (finPart (intensity d α) n) < ∞ := ae_all_iff.mpr fun n =>
    ae_count_lt_top hM (measurableSet_finPart _ n) (measure_finPart_ne_top _ n)
  filter_upwards [h] with ω hω
  exact finitize_apply_of_ne_top _ fun n =>
    ne_top_of_le_ne_top (hω n).ne (Measure.restrict_apply_le _ _)

/-! ### Support and pointwise bound of the small-mark integrand -/

lemma Hsmall_eq_zero {α β a : ℝ} (ha : 0 < a) (q : ℝ × (Fin d → ℝ)) {p : Atom (Fin d → ℝ)}
    (hp : p ∉ afterSet (Ioc 0 1) 0) (m : Measure (Atom (Fin d → ℝ))) :
    Hpart α β a q (Iic 1) p m = 0 := by
  unfold Hpart
  by_cases hz : p ∈ markSet (Iic (1 : ℝ))
  · rw [indicator_of_mem hz]
    have hl : link heat (weightTop β a) 0 q p = 0 := by
      unfold link
      split_ifs with h
      · have hz0 : p.2.2 ≤ 0 := by
          by_contra h0
          exact hp ⟨⟨not_le.mp h0, hz⟩, h.1⟩
        unfold weightTop
        rw [indicator_of_notMem (show p.2.2 ∉ Ioi a from fun h' => by
          simp only [mem_Ioi] at h'; linarith), zero_mul]
      · rfl
    unfold Gmild Gcut linkR
    rw [hl, ENNReal.toReal_zero, zero_mul, zero_mul, sub_zero]
  · rw [indicator_of_notMem hz]

lemma Iic_indicator_weightTop {β a : ℝ} :
    (Iic (1 : ℝ)).indicator (weightTop β a) = weight β a 1 := by
  funext z
  unfold weightTop weight
  by_cases h1 : z ∈ Iic (1 : ℝ)
  · rw [indicator_of_mem h1]
    by_cases h2 : z ∈ Ioi a
    · rw [indicator_of_mem h2, indicator_of_mem (show z ∈ Ioc a 1 from ⟨h2, h1⟩)]
    · rw [indicator_of_notMem h2, indicator_of_notMem (show z ∉ Ioc a 1 from fun h => h2 h.1)]
  · rw [indicator_of_notMem h1, indicator_of_notMem (show z ∉ Ioc a 1 from fun h => h1 h.2)]

lemma enorm_Hsmall_rpow_le (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 < r)
    (p : Atom (Fin d → ℝ)) (m : Measure (Atom (Fin d → ℝ))) :
    ‖Hpart α β a q (Iic 1) p m‖ₑ ^ r
      ≤ if 0 < p.1 ∧ p.1 < q.1 then weight β a 1 p.2.2 ^ r
          * (heat (q.1 - p.1) q.2 p.2.1 ^ r * Dfun α β a m (p.1, p.2.1) ^ r) else 0 := by
  refine (ENNReal.rpow_le_rpow (enorm_Hpart_le α β a q (Iic 1) p m) hr.le).trans (le_of_eq ?_)
  rw [Iic_indicator_weightTop]
  unfold link
  split_ifs
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    ring
  · rw [zero_mul, ENNReal.zero_rpow_of_pos hr]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β : ℝ}

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma measurable_evt_large (α β p p' : ℝ) (q : ℝ × (Fin d → ℝ)) (n : ℕ) :
    Measurable fun ω : Ω => evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) := by
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have h := (measurable_evt α β p p' q n).comp (N.restrict hA).measurable
  simp only [Function.comp_def, Kernel.restrict_apply] at h
  exact h

/-! ### The conditional bound `E[1_{event} D_a^r] ≤ 2^r E[1_{event} M_r]` -/

lemma lintegral_evt_Dfun_rpow_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {p p' r : ℝ} (hαr : α < r) (hr2 : r < 2) (q : ℝ × (Fin d → ℝ)) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (z : ℝ × (Fin d → ℝ)) (hz : 0 ≤ z.1) :
    ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) * Dfun α β a (N ω) z ^ r ∂P
      ≤ 2 ^ r * ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) z ∂P := by
  have hr1 : 1 ≤ r := by linarith
  have hE := measurable_evt_large (N := N) α β p p' q n
  have hU : Measurable fun ω => ENNReal.ofReal (uStar α β (N ω) z) ^ r :=
    (ENNReal.measurable_ofReal.comp ((measurable_uStar α β).comp
      (measurable_const.prodMk N.measurable))).pow_const r
  have hV : Measurable fun ω => cutVer α β a (N ω) z ^ r :=
    ((measurable_cutVer α β a).comp (measurable_const.prodMk N.measurable)).pow_const r
  have h1 : ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * ENNReal.ofReal (uStar α β (N ω) z) ^ r ∂P
      ≤ ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) z ∂P := by
    have e : ∀ᵐ ω ∂P, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * ENNReal.ofReal (uStar α β (N ω) z) ^ r
        = evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * ENNReal.ofReal (solLimit N α β P z ω) ^ r := by
      filter_upwards [ae_uStar_eq (β := β) hM hα hβ hz] with ω hω
      rw [hω]
    rw [lintegral_congr_ae e]
    exact lintegral_mul_solLimit_rpow_le_cond hM hα hβ hαr hr2 (measurable_evt α β p p' q n) z hz
  have h2 : ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * cutVer α β a (N ω) z ^ r ∂P
      ≤ ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) z ∂P := by
    have e : ∀ᵐ ω ∂P, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * cutVer α β a (N ω) z ^ r
        = evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * cutoffSolTop α β a (N ω) z ^ r := by
      filter_upwards [ae_cutVer_eq (β := β) hM] with ω hω
      rw [hω a z]
    rw [lintegral_congr_ae e]
    exact lintegral_mul_cutoffSolTop_rpow_le_cond hM hα hβ ha ha1 hαr hr2
      (measurable_evt α β p p' q n) z hz
  calc ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) * Dfun α β a (N ω) z ^ r ∂P
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ (r - 1) * (evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * ENNReal.ofReal (uStar α β (N ω) z) ^ r
          + evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * cutVer α β a (N ω) z ^ r) ∂P := by
        refine lintegral_mono fun ω => ?_
        calc evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) * Dfun α β a (N ω) z ^ r
            ≤ evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
              * ((2 : ℝ≥0∞) ^ (r - 1) * (ENNReal.ofReal (uStar α β (N ω) z) ^ r
                + cutVer α β a (N ω) z ^ r)) :=
              mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (Dfun_le a _ _) (by linarith)).trans
                (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr1))
          _ = _ := by ring
    _ = (2 : ℝ≥0∞) ^ (r - 1) * (∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * ENNReal.ofReal (uStar α β (N ω) z) ^ r ∂P
          + ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * cutVer α β a (N ω) z ^ r ∂P) := by
        have hEU : Measurable fun ω => evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
            * ENNReal.ofReal (uStar α β (N ω) z) ^ r := hE.mul hU
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_left hEU]
    _ ≤ (2 : ℝ≥0∞) ^ (r - 1) * (∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) z ∂P
          + ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) z ∂P) :=
        mul_le_mul' le_rfl (add_le_add h1 h2)
    _ = _ := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        conv_rhs => rw [show r = (r - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]

omit [IsProbabilityMeasure P] in
lemma measurable_condMoment_large (α β r : ℝ) :
    Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      condMoment α β r ((N u.2).restrict (markSet (Ioi 1))) u.1 := by
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have h := measurable_condMoment_kernel (N.restrict hA) α β r
  simp only [Kernel.restrict_apply] at h
  exact h

/-- `∫_0^t ∫ E[1_{event} ρ^r M_r(N_>)] dy ds ≤ n` for `r = p` and `r = p'`. -/
lemma setLIntegral_evt_condMoment_le (hM : SatisfiesMecke N P (intensity d α)) {p p' r : ℝ}
    (hr : r = p ∨ r = p') (q : ℝ × (Fin d → ℝ)) (n : ℕ) :
    ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * (heat (q.1 - s) q.2 y ^ r * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) (s, y))
        ∂P ≤ n := by
  have hG : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      evt α β p p' q n ((N u.2).restrict (markSet (Ioi 1)))
        * (heat (q.1 - u.1.1) q.2 u.1.2 ^ r
          * condMoment α β r ((N u.2).restrict (markSet (Ioi 1))) u.1) :=
    ((measurable_evt_large (N := N) α β p p' q n).comp measurable_snd).mul
      ((measurable_heat_pow r q).mul (measurable_condMoment_large α β r))
  rw [← lintegral_swap3 hG q.1]
  have e : ∀ ω, ∫⁻ s in Ioo 0 q.1, ∫⁻ y, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * (heat (q.1 - s) q.2 y ^ r * condMoment α β r ((N ω).restrict (markSet (Ioi 1))) (s, y))
      = evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * Psi α β r q ((N ω).restrict (markSet (Ioi 1))) := fun ω => by
    have hne : evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (evt_le_one _ _ _ _ _ _ _)
    simp_rw [lintegral_const_mul' _ _ hne]
    rfl
  simp_rw [e]
  calc ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * Psi α β r q ((N ω).restrict (markSet (Ioi 1))) ∂P
      ≤ ∫⁻ _ω, (n : ℝ≥0∞) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_finitize_restrict hM (markSet (Ioi 1))] with ω hω
        unfold evt
        rw [hω]
        split_ifs with h
        · rw [one_mul]
          rcases hr with hr | hr
          · rw [hr]; exact h.1
          · rw [hr]; exact h.2
        · rw [zero_mul]
          exact zero_le
    _ = n := by rw [lintegral_const, measure_univ, mul_one]

/-- For almost every `(s,y)`: `E[1_{event} ρ^p D_a^p] → 0` as `a ↓ 0`. -/
lemma ae_tendsto_evt_Dfun (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {p p' : ℝ} (hαp : α < p) (hpp : p < p')
    (hp2 : p' < 2) (q : ℝ × (Fin d → ℝ)) (n : ℕ) :
    ∀ᵐ z ∂(((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))).restrict
      (Ioo 0 q.1 ×ˢ univ)), Tendsto (fun a => ∫⁻ ω, evt α β p p' q n
        ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - z.1) q.2 z.2 ^ p
          * Dfun α β a (N ω) z ^ p) ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hp1 : 1 < p := by linarith
  have hE := measurable_evt_large (N := N) α β p p' q n
  -- finiteness of the conditional moment of order `p'` at almost every point
  have hG' : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      evt α β p p' q n ((N u.2).restrict (markSet (Ioi 1)))
        * (heat (q.1 - u.1.1) q.2 u.1.2 ^ p'
          * condMoment α β p' ((N u.2).restrict (markSet (Ioi 1))) u.1) :=
    (hE.comp measurable_snd).mul
      ((measurable_heat_pow p' q).mul (measurable_condMoment_large α β p'))
  have hG'm := hG'.lintegral_prod_right' (ν := P)
  have hI := setLIntegral_evt_condMoment_le (N := N) (P := P) (β := β) hM (p := p) (p' := p')
    (r := p') (Or.inr rfl) q n
  rw [setLIntegral_eq_prod (F := fun z => ∫⁻ ω, evt α β p p' q n
    ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - z.1) q.2 z.2 ^ p'
      * condMoment α β p' ((N ω).restrict (markSet (Ioi 1))) z) ∂P) hG'm q.1] at hI
  have hfin := ae_lt_top hG'm (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hI)
  filter_upwards [hfin, ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z h1 hz
  have hh0 : heat (q.1 - z.1) q.2 z.2 ≠ 0 := heat_ne_zero (by linarith [hz.1.2]) _ _
  have hhp : heat (q.1 - z.1) q.2 z.2 ^ p' ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hh0) (heat_ne_top _ _ _)).ne'
  obtain ⟨M', hM'⟩ : ∃ M', M' = ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
      * condMoment α β p' ((N ω).restrict (markSet (Ioi 1))) z ∂P := ⟨_, rfl⟩
  have hM'fin : M' ≠ ∞ := by
    intro htop
    have e : ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * (heat (q.1 - z.1) q.2 z.2 ^ p'
          * condMoment α β p' ((N ω).restrict (markSet (Ioi 1))) z) ∂P
        = heat (q.1 - z.1) q.2 z.2 ^ p' * M' := by
      rw [hM', ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        (heat_ne_top _ _ _))]
      exact lintegral_congr fun ω => by ring
    rw [e, htop, ENNReal.mul_top hhp] at h1
    exact lt_irrefl _ h1
  -- the interpolation bound
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = (p' - p) / (p' - 1) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : ℝ, e2 = (p - 1) / (p' - 1) := ⟨_, rfl⟩
  have he1p : 0 < e1 := he1 ▸ div_pos (by linarith) (by linarith)
  have he2p : 0 ≤ e2 := he2 ▸ (div_pos (by linarith) (by linarith)).le
  obtain ⟨K, hK⟩ : ∃ K, K = ((2 : ℝ≥0∞) ^ p' * M') ^ e2 := ⟨_, rfl⟩
  have hKfin : K ≠ ∞ := hK ▸ ENNReal.rpow_ne_top_of_nonneg he2p
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
      hM'fin)
  have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∫⁻ ω, evt α β p p' q n
        ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - z.1) q.2 z.2 ^ p
          * Dfun α β a (N ω) z ^ p) ∂P
      ≤ heat (q.1 - z.1) q.2 z.2 ^ p * ((∫⁻ ω, Dfun α β a (N ω) z ∂P) ^ e1 * K) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    have hD : Measurable fun ω => Dfun α β a (N ω) z :=
      (measurable_Dfun_kernel α β a).comp (measurable_const.prodMk measurable_id)
    have hint := lintegral_rpow_interp (P.withDensity fun ω => evt α β p p' q n
      ((N ω).restrict (markSet (Ioi 1)))) hD hp1 hpp
    rw [lintegral_withDensity_eq_lintegral_mul _ hE (hD.pow_const p),
      lintegral_withDensity_eq_lintegral_mul _ hE hD,
      lintegral_withDensity_eq_lintegral_mul _ hE (hD.pow_const p')] at hint
    simp only [Pi.mul_apply, ← he1, ← he2] at hint
    have hne : heat (q.1 - z.1) q.2 z.2 ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (heat_ne_top _ _ _)
    calc ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * (heat (q.1 - z.1) q.2 z.2 ^ p * Dfun α β a (N ω) z ^ p) ∂P
        = heat (q.1 - z.1) q.2 z.2 ^ p * ∫⁻ ω, evt α β p p' q n
            ((N ω).restrict (markSet (Ioi 1))) * Dfun α β a (N ω) z ^ p ∂P := by
          rw [← lintegral_const_mul' _ _ hne]
          exact lintegral_congr fun ω => by ring
      _ ≤ heat (q.1 - z.1) q.2 z.2 ^ p * ((∫⁻ ω, Dfun α β a (N ω) z ∂P) ^ e1 * K) := by
          refine mul_le_mul' le_rfl (hint.trans (mul_le_mul' ?_ ?_))
          · refine ENNReal.rpow_le_rpow (lintegral_mono fun ω => ?_) he1p.le
            calc evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) * Dfun α β a (N ω) z
                ≤ 1 * Dfun α β a (N ω) z := mul_le_mul' (evt_le_one _ _ _ _ _ _ _) le_rfl
              _ = Dfun α β a (N ω) z := one_mul _
          · rw [hK, hM']
            exact ENNReal.rpow_le_rpow (lintegral_evt_Dfun_rpow_le hM hα hβ (by linarith) hp2 q n
              ha.1 ha.2.le z hz.1.1.le) he2p
  -- the limit
  have hlim : Tendsto (fun a => heat (q.1 - z.1) q.2 z.2 ^ p
      * ((∫⁻ ω, Dfun α β a (N ω) z ∂P) ^ e1 * K)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((ENNReal.continuous_rpow_const (y := e1)).tendsto 0).comp
      (tendsto_lintegral_Dfun (N := N) (P := P) hM hα hα2 hαd hβ z.1 z.2 hz.1.1.le)
    rw [ENNReal.zero_rpow_of_pos he1p] at h0
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr hKfin))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (heat_ne_top _ _ _)) :
        (0 * K : ℝ≥0∞) ≠ 0 ∨ heat (q.1 - z.1) q.2 z.2 ^ p ≠ ∞)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun a => zero_le) hbound

lemma enorm_Hpart_le_add (α β a : ℝ) (q : ℝ × (Fin d → ℝ)) (I : Set ℝ) (p : Atom (Fin d → ℝ))
    (m : Measure (Atom (Fin d → ℝ))) :
    ‖Hpart α β a q I p m‖ₑ ≤ ‖Gmild α β a q p m‖ₑ + ‖Gcut α β a q p m‖ₑ := by
  unfold Hpart
  by_cases hp : p ∈ markSet I
  · rw [indicator_of_mem hp]
    exact eNorm_sub_le
  · rw [indicator_of_notMem hp, eNorm_zero]
    exact zero_le

/-- **`Lᵖ` bound on the event.**  For `0 < a`:
`E[1_{event} |J(H_{≤1})|^p] ≤ C_p κₚ ∫_0^t ∫ E[1_{event} ρ^p D_a^p] dy ds`. -/
lemma lintegral_density_compInt_rpow_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {p : ℝ} (hαp : α < p)
    (hp2 : p < 2) (q : ℝ × (Fin d → ℝ)) (E : Ω → ℝ≥0∞) (hE : Measurable E)
    (hEle : ∀ ω, E ω ≤ 1)
    (hMS : MeckeOn (afterSet (Ioc 0 1) 0) N (P.withDensity E) (intensity d α)) {a : ℝ} (ha : 0 < a) :
    ∫⁻ ω, E ω
        * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p ∂P
      ≤ ENNReal.ofReal (p * (2 ^ p / (2 - p) + 2 ^ (p + 1) / (p - 1)))
        * (condKappa α β p * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, E ω * (heat (q.1 - s) q.2 y ^ p
            * Dfun α β a (N ω) (s, y) ^ p) ∂P) := by
  have hp1 : 1 < p := by linarith
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hEne : ∀ ω, E ω ≠ ∞ := fun ω =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hEle ω)
  have : IsFiniteMeasure (P.withDensity fun ω => E ω) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc ∫⁻ ω, E ω ∂P
        ≤ ∫⁻ _ω, 1 ∂P := lintegral_mono hEle
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  -- the Mecke equation on the atoms with marks in `(0,1]`, under the event
  have hS : MeasurableSet (afterSet (X := Fin d → ℝ) (Ioc 0 1) 0) := by
    have h1 : Measurable fun p : Atom (Fin d → ℝ) => p.2.2 := by fun_prop
    have h := (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).preimage h1 |>.inter
      ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_fst)
    exact h
  -- integrability
  have hHm := measurable_Hpart α β a q (measurableSet_Iic (a := (1 : ℝ)))
  have hHk : Measurable fun ω => ∫⁻ p, ‖Hpart α β a q (Iic 1) p (N ω)‖ₑ ∂(intensity d α) :=
    (measurable_comp_kernel (N := N) hHm).eNorm.lintegral_prod_left'
  have hGmk : ∀ ω, Measurable fun p => ‖Gmild α β a q p (N ω)‖ₑ := fun ω => by
    have h1 : Measurable fun p : Atom (Fin d → ℝ) => uStar α β (N ω) (p.1, p.2.1) :=
      (measurable_uStar α β).comp (by fun_prop : Measurable fun p : Atom (Fin d → ℝ) =>
        ((p.1, p.2.1), N ω))
    have h2 : Measurable fun p => Gmild α β a q p (N ω) :=
      (measurable_linkR (measurable_weightTop β a) q).mul h1
    exact h2.eNorm
  have hGm2 : Measurable fun ω => ∫⁻ p, ‖Gmild α β a q p (N ω)‖ₑ ∂(intensity d α) :=
    (measurable_comp_kernel (N := N) (measurable_Gmild α β a q)).eNorm.lintegral_prod_left'
  have hint : ∫⁻ ω, ∫⁻ p, ‖Hpart α β a q (Iic 1) p (N ω)‖ₑ ∂(intensity d α)
      ∂(P.withDensity fun ω => E ω) ≠ ∞ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hE hHk]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨lintegral_Gmild_ne_top hM hα hα2 hαd hβ ha q, lintegral_Gcut_ne_top hM hα hβ ha q⟩) ?_
    rw [← lintegral_add_left hGm2]
    refine lintegral_mono fun ω => ?_
    simp only [Pi.mul_apply]
    calc E ω
          * ∫⁻ p, ‖Hpart α β a q (Iic 1) p (N ω)‖ₑ ∂(intensity d α)
        ≤ 1 * ∫⁻ p, ‖Gmild α β a q p (N ω)‖ₑ + ‖Gcut α β a q p (N ω)‖ₑ ∂(intensity d α) :=
          mul_le_mul' (hEle ω) (lintegral_mono fun p => enorm_Hpart_le_add α β a q _ p _)
      _ = _ := by rw [one_mul, lintegral_add_left (hGmk ω)]
  have hLp := lintegral_compInt_rpow_le_of_sigmaFinite hMS hS hHm
    (fun p m hp => Hsmall_eq_zero ha q hp m) (isPredictableFun_Hpart α β a q _) hint hp1 hp2
  have hJ : Measurable fun ω =>
      ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p :=
    (measurable_compInt_kernel N hHm).eNorm.pow_const p
  have hHkp : Measurable fun ω => ∫⁻ p_1, ‖Hpart α β a q (Iic 1) p_1 (N ω)‖ₑ ^ p
      ∂(intensity d α) :=
    ((measurable_comp_kernel (N := N) hHm).eNorm.pow_const p).lintegral_prod_left'
  rw [lintegral_withDensity_eq_lintegral_mul _ hE hJ,
    lintegral_withDensity_eq_lintegral_mul _ hE hHkp] at hLp
  simp only [Pi.mul_apply] at hLp
  refine hLp.trans (mul_le_mul' le_rfl ?_)
  -- the intensity integral
  have hG : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      E u.2
        * (heat (q.1 - u.1.1) q.2 u.1.2 ^ p * Dfun α β a (N u.2) u.1 ^ p) :=
    (hE.comp measurable_snd).mul
      ((measurable_heat_pow p q).mul ((measurable_Dfun_kernel α β a).pow_const p))
  have hw : Measurable fun z => weight β a 1 z ^ p := (measurable_weight β a 1).pow_const p
  calc ∫⁻ ω, E ω
        * ∫⁻ p_1, ‖Hpart α β a q (Iic 1) p_1 (N ω)‖ₑ ^ p ∂(intensity d α) ∂P
      ≤ ∫⁻ ω, ∫⁻ p_1, (if 0 < p_1.1 ∧ p_1.1 < q.1 then weight β a 1 p_1.2.2 ^ p
          * (E ω
            * (heat (q.1 - p_1.1) q.2 p_1.2.1 ^ p * Dfun α β a (N ω) (p_1.1, p_1.2.1) ^ p))
          else 0) ∂(intensity d α) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← lintegral_const_mul' _ _ (hEne ω)]
        refine lintegral_mono fun p_1 => ?_
        refine (mul_le_mul' le_rfl (enorm_Hsmall_rpow_le α β a q (by linarith) p_1 _)).trans
          (le_of_eq ?_)
        split_ifs
        · ring
        · rw [mul_zero]
    _ = (∫⁻ z, weight β a 1 z ^ p ∂(levyMeasure α)) * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω,
          E ω
            * (heat (q.1 - s) q.2 y ^ p * Dfun α β a (N ω) (s, y) ^ p) ∂P :=
        lintegral_lintegral_intensity (α := α) hw hG q.1
    _ ≤ _ := by
        refine mul_le_mul' ?_ le_rfl
        refine (lintegral_weight_rpow_le hα0 hβ ha.le hαp).trans (le_of_eq ?_)
        rw [Real.one_rpow, mul_one, condKappa]

lemma lintegral_evt_compInt_rpow_le (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {p p' : ℝ} (hαp : α < p)
    (hp2 : p < 2) (q : ℝ × (Fin d → ℝ)) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p ∂P
      ≤ ENNReal.ofReal (p * (2 ^ p / (2 - p) + 2 ^ (p + 1) / (p - 1)))
        * (condKappa α β p * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, evt α β p p' q n
          ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - s) q.2 y ^ p
            * Dfun α β a (N ω) (s, y) ^ p) ∂P) := by
  have hA : MeasurableSet (markSet (X := Fin d → ℝ) (Ioi (1 : ℝ))) :=
    measurableSet_markSet measurableSet_Ioi
  have hE := measurable_evt_large (N := N) α β p p' q n
  have hEle : ∀ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) ≤ 1 := fun ω =>
    evt_le_one _ _ _ _ _ _ _
  have hMS : MeckeOn (afterSet (Ioc 0 1) 0) N (P.withDensity fun ω => evt α β p p' q n
      ((N ω).restrict (markSet (Ioi 1)))) (intensity d α) :=
    (meckeOn_of_satisfiesMecke hM _).withDensity
      (fun m => evt α β p p' q n (m.restrict (markSet (Ioi 1)))) hE
      (fun ω x hx => congrArg _ (restrict_add_dirac_of_notMem hA _
        fun hxA => not_lt.mpr hx.1.2 hxA))
  exact lintegral_density_compInt_rpow_le hM hα hα2 hαd hβ hαp hp2 q _ hE hEle hMS ha

/-- For each `n`: `E[1_{event} |J(H_{≤1})|^p] → 0` as `a ↓ 0`. -/
lemma tendsto_lintegral_evt_compInt (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {p p' : ℝ} (hαp : α < p)
    (hpp : p < p') (hp2 : p' < 2) (q : ℝ × (Fin d → ℝ)) (n : ℕ) :
    Tendsto (fun a => ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hE := measurable_evt_large (N := N) α β p p' q n
  have hF : ∀ a, Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      evt α β p p' q n ((N u.2).restrict (markSet (Ioi 1)))
        * (heat (q.1 - u.1.1) q.2 u.1.2 ^ p * Dfun α β a (N u.2) u.1 ^ p) := fun a =>
    (hE.comp measurable_snd).mul
      ((measurable_heat_pow p q).mul ((measurable_Dfun_kernel α β a).pow_const p))
  have hFm : ∀ a, Measurable fun z : ℝ × (Fin d → ℝ) => ∫⁻ ω, evt α β p p' q n
      ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - z.1) q.2 z.2 ^ p
        * Dfun α β a (N ω) z ^ p) ∂P := fun a => (hF a).lintegral_prod_right'
  have hBG : Measurable fun u : (ℝ × (Fin d → ℝ)) × Ω =>
      evt α β p p' q n ((N u.2).restrict (markSet (Ioi 1)))
        * (heat (q.1 - u.1.1) q.2 u.1.2 ^ p
          * condMoment α β p ((N u.2).restrict (markSet (Ioi 1))) u.1) :=
    (hE.comp measurable_snd).mul ((measurable_heat_pow p q).mul (measurable_condMoment_large α β p))
  have hB : Measurable fun z : ℝ × (Fin d → ℝ) => 2 ^ p * ∫⁻ ω, evt α β p p' q n
      ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - z.1) q.2 z.2 ^ p
        * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) z) ∂P :=
    measurable_const.mul hBG.lintegral_prod_right'
  have h2ne : (2 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith)
    ENNReal.ofNat_ne_top
  have hI : Tendsto (fun a => ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, evt α β p p' q n
      ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - s) q.2 y ^ p
        * Dfun α β a (N ω) (s, y) ^ p) ∂P) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_setLIntegral_zero (F := fun a z => ∫⁻ ω, evt α β p p' q n
      ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - z.1) q.2 z.2 ^ p
        * Dfun α β a (N ω) z ^ p) ∂P) hFm ?_ hB ?_
      (ae_tendsto_evt_Dfun hM hα hα2 hαd hβ hαp hpp hp2 q n)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha s y hs
      have hne : heat (q.1 - s) q.2 y ^ p ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by linarith) (heat_ne_top _ _ _)
      have e1 : ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
            * (heat (q.1 - s) q.2 y ^ p * Dfun α β a (N ω) (s, y) ^ p) ∂P
          = heat (q.1 - s) q.2 y ^ p * ∫⁻ ω, evt α β p p' q n
            ((N ω).restrict (markSet (Ioi 1))) * Dfun α β a (N ω) (s, y) ^ p ∂P := by
        rw [← lintegral_const_mul' _ _ hne]
        exact lintegral_congr fun ω => by ring
      have e2 : 2 ^ p * ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
            * (heat (q.1 - s) q.2 y ^ p
              * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) (s, y)) ∂P
          = heat (q.1 - s) q.2 y ^ p * (2 ^ p * ∫⁻ ω, evt α β p p' q n
            ((N ω).restrict (markSet (Ioi 1)))
              * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) (s, y) ∂P) := by
        have e3 : ∫⁻ ω, evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
              * (heat (q.1 - s) q.2 y ^ p
                * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) (s, y)) ∂P
            = heat (q.1 - s) q.2 y ^ p * ∫⁻ ω, evt α β p p' q n
              ((N ω).restrict (markSet (Ioi 1)))
                * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) (s, y) ∂P := by
          rw [← lintegral_const_mul' _ _ hne]
          exact lintegral_congr fun ω => by ring
        rw [e3]
        ring
      show _ ≤ 2 ^ p * _
      rw [e1, e2]
      exact mul_le_mul' le_rfl (lintegral_evt_Dfun_rpow_le hM hα hβ hαp (by linarith) q n ha.1
        ha.2.le (s, y) hs.1.le)
    · have h := setLIntegral_evt_condMoment_le (N := N) (P := P) (β := β) hM (p := p)
        (p' := p') (r := p) (Or.inl rfl) q n
      have e : ∫⁻ s in Ioo 0 q.1, ∫⁻ y, 2 ^ p * ∫⁻ ω, evt α β p p' q n
            ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - (s, y).1) q.2 (s, y).2 ^ p
              * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) (s, y)) ∂P
          = 2 ^ p * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, ∫⁻ ω, evt α β p p' q n
            ((N ω).restrict (markSet (Ioi 1))) * (heat (q.1 - s) q.2 y ^ p
              * condMoment α β p ((N ω).restrict (markSet (Ioi 1))) (s, y)) ∂P := by
        simp_rw [lintegral_const_mul' _ _ h2ne]
      rw [e]
      exact ENNReal.mul_ne_top h2ne (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) h)
  have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hI
    (Or.inr (ENNReal.ofReal_ne_top (r := α * β ^ p / (p - α))) :
      (0 : ℝ≥0∞) ≠ 0 ∨ condKappa α β p ≠ ∞))
    (Or.inr ENNReal.ofReal_ne_top : (condKappa α β p * 0 : ℝ≥0∞) ≠ 0 ∨
      ENNReal.ofReal (p * (2 ^ p / (2 - p) + 2 ^ (p + 1) / (p - 1))) ≠ ∞)
  simp only [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun a => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact lintegral_evt_compInt_rpow_le hM hα hα2 hαd hβ hαp (by linarith) q n ha

/-- **The small marks.**  If `Ψ_p(N_>)` and `Ψ_{p'}(N_>)` are finite almost surely, then
`J(H_{≤1}) → 0` in probability as `a ↓ 0`. -/
theorem tendstoInMeasure_compInt_Hsmall (hM : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hαd : (d : ℝ) * (α - 1) / 2 < 1) (hβ : 0 ≤ β) {p p' : ℝ} (hαp : α < p)
    (hpp : p < p') (hp2 : p' < 2) (q : ℝ × (Fin d → ℝ))
    (hΦ : ∀ᵐ ω ∂P, Psi α β p q ((N ω).restrict (markSet (Ioi 1))) < ∞
      ∧ Psi α β p' q ((N ω).restrict (markSet (Ioi 1))) < ∞) :
    TendstoInMeasure P (fun a ω => compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω))
      (𝓝[>] 0) (fun _ => 0) := by
  have hp0 : 0 < p := by linarith
  have hE : ∀ n, Measurable fun ω : Ω => evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) :=
    fun n => measurable_evt_large α β p p' q n
  -- the bad events have small probability
  have hbad : Tendsto (fun n : ℕ => P {ω | evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
      = 0}) atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ => {ω | evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
        = 0} := fun n n' hnn ω hω => by
      simp only [mem_ofPred_eq] at hω ⊢
      exact le_antisymm (hω ▸ evt_mono α β p p' q _ hnn) zero_le
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ =>
      {ω | evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) = 0})
      (fun n => ((hE n) (measurableSet_singleton 0)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : P (⋂ n : ℕ, {ω | evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) = 0}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ, ae_finitize_restrict hM (markSet (Ioi 1))] with ω hω hfin hmem
      obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt hω.1.ne
      obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt hω.2.ne
      have hn := mem_iInter.mp hmem (max n₁ n₂)
      simp only [mem_ofPred_eq] at hn
      unfold evt at hn
      rw [hfin, ite_eq_left ⟨hn₁.le.trans (Nat.cast_le.mpr (le_max_left _ _)),
        hn₂.le.trans (Nat.cast_le.mpr (le_max_right _ _))⟩] at hn
      exact one_ne_zero hn
    rw [h0] at h
    exact h
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.mp hbad) (δ / 2) hδ2).exists
  have hεp0 : ε ^ p ≠ 0 := (ENNReal.rpow_pos hε hεt).ne'
  have hεpt : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hεt
  have hsmall := (ENNReal.tendsto_nhds_zero.mp (tendsto_lintegral_evt_compInt hM hα hα2 hαd hβ
    hαp hpp hp2 q n)) (ε ^ p * (δ / 2)) (ENNReal.mul_pos hεp0 hδ2.ne')
  filter_upwards [hsmall] with a ha
  have hJ : Measurable fun ω => compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω) :=
    measurable_compInt_kernel N (measurable_Hpart α β a q measurableSet_Iic)
  have hg : Measurable fun ω => evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
      * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p :=
    (hE n).mul (hJ.eNorm.pow_const p)
  have hsub : {ω | ε ≤ edist (compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)) 0}
      ⊆ {ω | evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) = 0}
        ∪ {ω | ε ^ p ≤ evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p} := by
    intro ω hω
    simp only [mem_ofPred_eq, edist_zero_right] at hω
    by_cases h0 : evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) = 0
    · exact Or.inl h0
    · right
      have h1 : evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) = 1 := by
        unfold evt at h0 ⊢
        split_ifs at h0 ⊢
        · rfl
        · exact absurd rfl h0
      simp only [mem_ofPred_eq]
      rw [h1, one_mul]
      exact ENNReal.rpow_le_rpow hω hp0.le
  have hM2 : ε ^ p * P {ω | ε ^ p ≤ evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
      * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p} ≤ ε ^ p * (δ / 2) :=
    (mul_meas_ge_le_lintegral₀ hg.aemeasurable _).trans ha
  have hM3 := (ENNReal.mul_le_mul_iff_right hεp0 hεpt).mp hM2
  calc P {ω | ε ≤ edist (compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)) 0}
      ≤ P {ω | evt α β p p' q n ((N ω).restrict (markSet (Ioi 1))) = 0}
        + P {ω | ε ^ p ≤ evt α β p p' q n ((N ω).restrict (markSet (Ioi 1)))
          * ‖compInt (Hpart α β a q (Iic 1)) (intensity d α) (N ω)‖ₑ ^ p} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hM3
    _ = δ := ENNReal.add_halves δ

end StablePAM
