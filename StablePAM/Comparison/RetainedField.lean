import StablePAM.Comparison.RetainedCutoffM

/-! The pathwise contribution of retained large marks to the convexity remainder. -/
open MeasureTheory ProbabilityTheory Set Real ENNReal
open scoped Classical
namespace StablePAM.SectionFour

/-- Induction on the Poisson count in a deterministic finite-intensity set. The
configuration outside that set can be arbitrary in the zero-count case. -/
private theorem ae_of_insert_induction {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {N : Kernel Ω S} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S}
    (hN : SatisfiesMecke N P μ) {B : Set S} (hB : MeasurableSet B) (hf : μ B ≠ ∞)
    (A : Measure S → Prop) (hm : MeasurableSet {ω | A (N ω)})
    (hm' : MeasurableSet {v : S × Ω | A (N v.2 + Measure.dirac v.1)})
    (hzero : ∀ ω, N ω B = 0 → A (N ω))
    (hstep : ∀ z ∈ B, ∀ ω, A (N ω) → A (N ω + Measure.dirac z)) :
    ∀ᵐ ω ∂P, A (N ω) := by
  classical
  have count (n : ℕ) : ∀ᵐ ω ∂P, N ω B = n → A (N ω) := by
    induction n with
    | zero => exact ae_of_all _ fun ω h => hzero ω (by simpa using h)
    | succ n ih =>
      let bad := fun (m : Measure S) => m B = (n+1 : ℕ) ∧ ¬ A m
      let F := fun (z : S) (m : Measure S) => if z ∈ B ∧ bad m then (1 : ℝ≥0∞) else 0
      have hb : MeasurableSet {ω | bad (N ω)} :=
        (measurableSet_eq_fun (N.measurable_coe hB) measurable_const).inter hm.compl
      have hc : Measurable fun v : S × Ω => (N v.2 + Measure.dirac v.1) B := by
        simp only [add_apply,Measure.dirac_apply' _ hB]
        exact ((N.measurable_coe hB).comp measurable_snd).add ((measurable_const.indicator hB).comp measurable_fst)
      have me := hN.mecke F (Measurable.ite ((hB.preimage measurable_fst).inter (hb.preimage measurable_snd))
        measurable_const measurable_const) (Measurable.ite ((hB.preimage measurable_fst).inter
        ((measurableSet_eq_fun hc measurable_const).inter hm'.compl)) measurable_const measurable_const)
      have hr (z : S) : (∫⁻ ω, F z (N ω + Measure.dirac z) ∂P) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ih] with ω hω
        by_cases hz : z ∈ B
        · have he : (N ω + Measure.dirac z) B = N ω B + 1 := by
            simp [Measure.dirac_apply' _ hB,indicator_of_mem hz]
          have h : ¬bad (N ω + Measure.dirac z) := by
            rintro ⟨hn,ha⟩
            rw [he,Nat.cast_succ] at hn
            exact ha (hstep z hz ω (hω (ENNReal.add_left_inj ENNReal.one_ne_top |>.mp hn)))
          simp [F,h]
        · simp [F,hz]
      simp_rw [hr] at me
      rw [lintegral_zero] at me
      let f := fun ω => if bad (N ω) then N ω B else 0
      have hleft (ω : Ω) : (∫⁻ z, F z (N ω) ∂N ω) = f ω := by
        by_cases h : bad (N ω)
        · simpa [F,f,h,indicator] using lintegral_indicator_const (μ := N ω) (c := (1:ℝ≥0∞)) hB
        · simp [F,f,h]
      rw [lintegral_congr hleft] at me
      filter_upwards [(lintegral_eq_zero_iff (Measurable.ite hb (N.measurable_coe hB) measurable_const)).mp
        (show (∫⁻ ω, f ω ∂P) = 0 from me)] with ω hω
      intro hn
      by_contra h
      have hb' : bad (N ω) := ⟨hn,h⟩
      simp [hb',hn] at hω
  filter_upwards [ae_all_iff.mpr count,ae_count_nat hN hB hf] with ω h ⟨n,hn⟩
  exact h n hn

variable {d : ℕ}
private noncomputable def heatFloor (d : ℕ) (t : ℝ) :=
  ((√(5*Real.pi*t/4))⁻¹ * exp (-(2/t))) ^ d

/-- The deterministic coefficient c₁ on the time windows and the unit spatial cube. -/
noncomputable def retainedCoefficient (d : ℕ) (α t : ℝ) :=
  heatFloor d t / 4 * Real.exp (-(α/(α-1)*t))

theorem retainedCoefficient_pos {α t : ℝ} (ht : 0 < t) : 0 < retainedCoefficient d α t := by
  unfold retainedCoefficient heatFloor; positivity

private lemma heat_floor {t r s : ℝ} (ht : 0 < t) (hr : r ∈ Icc (t/8) (t/4))
    (hs : s ∈ Icc (t/2) (3*t/4)) (y w : Fin d → ℝ)
    (hw : w ∈ Icc (fun i => y i-1) (fun i => y i+1)) :
    ENNReal.ofReal (heatFloor d t) ≤ heat (s-r) y w := by
  have hlow : t/4 ≤ s-r := by linarith [hs.1,hr.2]
  have hhi : s-r ≤ 5*t/8 := by linarith [hs.2,hr.1]
  have hpos : 0 < s-r := by linarith
  apply ENNReal.ofReal_le_ofReal
  unfold heatFloor
  let k := (√(5*Real.pi*t/4))⁻¹ * exp (-(2/t))
  change k^d ≤ _
  rw [show k^d = ∏ _ : Fin d, k by simp]
  apply Finset.prod_le_prod₀
  · intros; dsimp [k]; positivity
  intro i _
  unfold heat1
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · apply inv_anti₀ (by positivity)
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  · apply Real.exp_le_exp.mpr
    have hx : (y i-w i)^2 ≤ 1 := by
      have h₁ := hw.1 i
      have h₂ := hw.2 i
      change y i-1 ≤ w i at h₁
      change w i ≤ y i+1 at h₂
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(y i-w i)) (by linarith : 0 ≤ 1+(y i-w i))]
    rw [neg_div,neg_le_neg_iff]
    apply (div_le_div_iff₀ (by positivity) ht).mpr
    nlinarith [mul_le_mul_of_nonneg_right hx ht.le]

private lemma big_increment {α β a b t : ℝ} (hα : 1 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (ha : 0 < a) (hb : 1 ≤ b)
    (q : ℝ × (Fin d → ℝ)) (hq : q.1 ∈ Icc (t/2) (3*t/4))
    (z : Atom (Fin d → ℝ)) (hr : z.1 ∈ Icc (t/8) (t/4))
    (hx : z.2.1 ∈ Icc (fun i => q.2 i-1) (fun i => q.2 i+1)) (hz : z.2.2 ∈ Ioc a b)
    (n : Measure (Atom (Fin d → ℝ))) [SFinite n] (hg : retainedGood α β a q z n) :
    cutoffSol α β a b n q + ENNReal.ofReal (retainedCoefficient d α t * (β*z.2.2)) ≤
      cutoffSol α β a b (n + Measure.dirac z) q := by
  let D := mass α β a b - mass α β a 1
  let damp (u : ℝ) := ENNReal.ofReal (exp (-(D*u)))
  have hα0 := zero_lt_one.trans hα
  have hden := sub_pos.mpr hα
  have hD : D ≤ α/(α-1) := by
    have h₁ := mass_add_massTop α β a b
    have h₂ := mass_add_massTop α β a 1
    have h₃ := massTop_nonneg hα hβ.le (zero_lt_one.trans_le hb)
    have h := mul_le_mul_of_nonneg_left hβ1 hα0.le
    have h₄ : massTop α β 1 ≤ α/(α-1) := by
      simp only [massTop,Real.one_rpow,mul_one]
      apply div_le_div_of_nonneg_right _ hden.le
      simpa using h
    dsimp [D]; linarith
  have hmono : weight β a 1 ≤ weight β a b := by
    intro v
    by_cases h : v ∈ Ioc a 1
    · simp [weight,indicator_of_mem h,indicator_of_mem (show v ∈ Ioc a b from ⟨h.1,h.2.trans hb⟩)]
    · simp [weight,indicator_of_notMem h]
  have hr₀ : 0 < z.1 := by linarith [hr.1]
  have hrs : z.1 < q.1 := by linarith [hq.1,hr.2]
  have hu : damp z.1 * cutoffSol α β a 1 n (z.1,z.2.1) ≤ cutoffSol α β a b n (z.1,z.2.1) := by
    simpa only [cutoffSol,damp,D,sub_zero] using sol_ge heat 0 (fun _ => 1) hmono (mass α β a 1) (mass α β a b) n (z.1,z.2.1)
  have hk : damp (q.1-z.1) * cutoffKernel α β a 1 n z.1 z.2.1 q ≤ cutoffKernel α β a b n z.1 z.2.1 q :=
    sol_ge heat z.1 (kprof heat z.1 z.2.1) hmono _ _ n q
  have hheat := heat_floor ht hr hq q.2 z.2.1 hx
  have hfloor : 0 ≤ heatFloor d t := by unfold heatFloor; positivity
  have hib : 0 ≤ β*z.2.2 := mul_nonneg hβ.le (ha.trans hz.1).le
  have he : ENNReal.ofReal (retainedCoefficient d α t * (β*z.2.2)) ≤
      ENNReal.ofReal (β*z.2.2) * (damp z.1 * (1/2)) * (damp (q.1-z.1) * (ENNReal.ofReal (heatFloor d t)/2)) := by
    have hcomp : exp (-(α/(α-1)*t)) ≤ exp (-(D*z.1)) * exp (-(D*(q.1-z.1))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hD (hr₀.trans hrs).le,
        mul_le_mul_of_nonneg_left (show q.1 ≤ t by linarith [hq.2]) (div_nonneg hα0.le hden.le)]
    have hre : retainedCoefficient d α t * (β*z.2.2) ≤ (β*z.2.2) * (exp (-(D*z.1))*(1/2)) *
        (exp (-(D*(q.1-z.1))) * (heatFloor d t/2)) := by
      unfold retainedCoefficient
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hfloor) hib]
    apply (ENNReal.ofReal_le_ofReal hre).trans_eq
    unfold damp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hib,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have hfull := sol_insert_eq heat (weight β a b) 0 (fun _ => 1) measurable_heat
    (measurable_weight _ _ _) measurable_const (mass α β a b) n z hr₀ q hrs
  change cutoffSol _ _ _ _ _ _ = cutoffSol _ _ _ _ _ _ + weight β a b z.2.2 *
    cutoffSol _ _ _ _ _ (z.1,z.2.1) * cutoffKernel _ _ _ _ _ z.1 z.2.1 q at hfull
  rw [hfull,show weight β a b z.2.2 = ENNReal.ofReal (β*z.2.2) from indicator_of_mem hz _]
  apply add_le_add le_rfl
  apply he.trans
  exact mul_le_mul' (mul_le_mul' le_rfl ((mul_le_mul' le_rfl hg.1).trans hu))
    ((mul_le_mul' le_rfl ((mul_le_mul' hheat (le_rfl (a := (2:ℝ≥0∞)⁻¹))).trans hg.2)).trans hk)

/-- The nonzero retained weight locates the atom in all three manuscript windows. -/
theorem retainedWeight_support {α β t L U : ℝ} {y : Fin d → ℝ} {z : Atom (Fin d → ℝ)}
    (hα : 0 < α) (hw : retainedWeight α β t L U y z ≠ 0) :
    z.1 ∈ Icc (t/8) (t/4) ∧ z.2.1 ∈ Icc (fun i => y i-1) (fun i => y i+1) ∧
    z.2.2 ∈ Ioc L U ∧ retainedWeight α β t L U y z = ENNReal.ofReal (β*z.2.2)^α := by
  by_cases hr : z.1 ∈ Icc (t/8) (t/4)
  · by_cases hx : z.2.1 ∈ Icc (fun i => y i-1) (fun i => y i+1)
    · by_cases hz : z.2.2 ∈ Ioc L U
      · exact ⟨hr,hx,hz,by simp [retainedWeight,weight,hr,hx,hz]⟩
      · exact (hw (by simp [retainedWeight,weight,hz,ENNReal.zero_rpow_of_pos hα])).elim
    · exact (hw (by simp [retainedWeight,hx])).elim
  · exact (hw (by simp [retainedWeight,hr])).elim

section Configuration
universe uΩ
variable {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β a b t R ι K₀ : ℝ}
  {q : ℝ × (Fin d → ℝ)}

/-- Sum of the retained weights over atoms passing both small-mark tests. -/
noncomputable def retainedSum (α β a t L U : ℝ) (q : ℝ × (Fin d → ℝ))
    (n : Measure (Atom (Fin d → ℝ))) :=
  ∫⁻ z, if retainedGood α β a q z n then retainedWeight α β t L U q.2 z else 0 ∂n

local notation "W" => retainedWeight α β t (K₀/β) (R^ι/β) (Prod.snd q)
local notation "G" => retainedGood α β a q
local notation "c₁" => retainedCoefficient d α t
local notation "S" => retainedSum α β a t (K₀/β) (R^ι/β) q
local notation "u" => fun n : Measure (Atom (Fin d → ℝ)) => cutoffSol α β a b n q

set_option maxHeartbeats 600000 in
/-- Almost-sure field domination of the weighted sum over good retained atoms. -/
theorem retained_pathwise (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) (hR : 0 < R)
    (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K₀) (hband : K₀ ≤ R^ι)
    (hub : R^ι/β ≤ b) (hthreshold : 2 ≤ c₁*K₀) (hq : q.1 ∈ Icc (t/2) (3*t/4)) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (markPsi α 2 / 2^α * c₁^α) * S (N ω) ≤
      ENNReal.ofReal (markPsi α (u (N ω)).toReal) := by
  classical
  let B := {z | W z ≠ 0}
  let A := fun n : Measure (Atom (Fin d → ℝ)) =>
    S n = 0 ∨ (2 ≤ u n ∧ ENNReal.ofReal c₁ ^ α * S n ≤ u n ^ α)
  have hc := retainedCoefficient_pos (d := d) (α := α) ht
  have hα0 := zero_lt_one.trans hα
  have hlarge := (one_le_div hβ).mpr (hβ1.trans hK)
  have hb := hlarge.trans ((div_le_div_of_nonneg_right hband hβ.le).trans hub)
  have hW := measurable_retainedWeight α β t (K₀/β) (R^ι/β) q.2
  have hB : MeasurableSet B := (measurableSet_eq_fun hW measurable_const).compl
  have hi := retainedWeight_intensity (t := t) q.2 hα0 hβ hR (zero_lt_one.trans_le hK) hband
  have hfinite : intensity d α B ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∫⁻ z, W z ∂intensity d α)
    · rw [hi]; finiteness
    rw [← one_mul (intensity d α B), ← lintegral_indicator_const hB]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ B
    · obtain ⟨_,_,hz',hw⟩ := retainedWeight_support hα0 hz
      rw [indicator_of_mem hz,hw]
      apply ENNReal.one_le_rpow _ hα0
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hK.trans (by simpa [mul_comm] using ((div_lt_iff₀ hβ).mp hz'.1).le))
    · simp [indicator_of_notMem hz]
  have hmeas {T : Type uΩ} [MeasurableSpace T] (M : Kernel T (Atom (Fin d → ℝ))) [IsSFiniteKernel M] :
      MeasurableSet {v | A (M v)} := by
    have hg : MeasurableSet {v : T × Atom (Fin d → ℝ) | G v.2 (M v.1)} :=
      measurable_good (M.comap Prod.fst measurable_fst) α β a q Prod.snd measurable_snd
    have hs : Measurable (fun v => S (M v)) :=
      Measurable.lintegral_kernel_prod_right' (κ := M) (Measurable.ite hg (hW.comp measurable_snd) measurable_const)
    have hu₀ := (measurable_cutoffSol (N := M) (α := α) (β := β)
      (a := a) (b := b)).comp (measurable_const.prodMk measurable_id : Measurable (fun v : T => (q,v)))
    have hu : Measurable (fun v => u (M v)) := by simpa only [Function.comp_def] using hu₀
    exact (measurableSet_eq_fun hs measurable_const).union ((measurableSet_le measurable_const hu).inter
      (measurableSet_le (measurable_const.mul hs) (hu.pow_const α)))
  let added := N.comap (Prod.snd : Atom (Fin d → ℝ) × Ω → Ω) measurable_snd +
    Kernel.deterministic Prod.fst measurable_fst
  have : IsSFiniteKernel added := by dsimp [added]; infer_instance
  have hind := ae_of_insert_induction hN hB hfinite A (hmeas N)
    (by simpa only [added,add_apply,Kernel.comap_apply,Kernel.deterministic_apply] using hmeas added)
  have hbase (ω : Ω) (hzero : N ω B = 0) : A (N ω) := by
    left
    apply lintegral_eq_zero_of_ae_eq_zero
    have hout : ∀ᵐ z ∂N ω, z ∉ B := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hout] with z hz
    have hw : W z = 0 := by simpa [B] using hz
    simp [hw]
  have hstep (z) (hz : z ∈ B) (ω : Ω) (hprev : A (N ω)) : A (N ω + Measure.dirac z) := by
    obtain ⟨hr,hx,hz',hw⟩ := retainedWeight_support hα0 hz
    have hzm := hlarge.trans_lt hz'.1
    have hmark : K₀ ≤ β*z.2.2 := by simpa [mul_comm] using ((div_lt_iff₀ hβ).mp hz'.1).le
    have hs : S (N ω + Measure.dirac z) = S (N ω) + (if G z (N ω) then W z else 0) := by
      simp only [retainedSum,retainedGood_insert_at _ z hzm,lintegral_add_measure,lintegral_dirac]
    have hu : u (N ω) ≤ u (N ω + Measure.dirac z) := by
      have h := sol_insert_eq heat (weight β a b) 0 (fun _ => 1) measurable_heat
        (measurable_weight _ _ _) measurable_const (mass α β a b) (N ω) z (by linarith [hr.1] : 0 < z.1) q
        (by linarith [hr.2,hq.1])
      exact (le_add_right le_rfl).trans_eq h.symm
    by_cases hg : G z (N ω)
    · right
      let v := ENNReal.ofReal (c₁ * (β*z.2.2))
      have hinc : u (N ω) + v ≤ u (N ω + Measure.dirac z) := big_increment hα hβ hβ1 ht ha hb q hq z hr hx
        ⟨ha1.trans_lt hzm,hz'.2.trans hub⟩ (N ω) hg
      have hv : (2:ℝ≥0∞) ≤ v := by
        rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal (hthreshold.trans (mul_le_mul_of_nonneg_left hmark hc.le))
      have hprior : ENNReal.ofReal c₁ ^α * S (N ω) ≤ u (N ω)^α := hprev.elim (fun h => by simp [h]) And.right
      refine ⟨hv.trans ((le_add_left le_rfl).trans hinc), ?_⟩
      rw [hs,ite_eq_left hg,mul_add,hw,← ENNReal.mul_rpow_of_nonneg _ _ hα0.le,← ENNReal.ofReal_mul hc.le]
      exact (add_le_add hprior (le_rfl (a := v^α))).trans
        ((ENNReal.add_rpow_le_rpow_add _ _ hα.le).trans (ENNReal.rpow_le_rpow hinc hα0.le))
    · rw [ite_eq_right hg,add_zero] at hs
      rcases hprev with h | ⟨htwo,hpow⟩
      · exact Or.inl (hs.trans h)
      · exact Or.inr ⟨htwo.trans hu, hs ▸ hpow.trans (ENNReal.rpow_le_rpow hu hα0.le)⟩
  filter_upwards [hind hbase hstep,ae_cutoffSol_lt_top hN hα hβ.le ha (ha1.trans hb)
    (by linarith [hq.1] : 0 ≤ q.1) q.2] with ω h hfin
  rcases h with hs | ⟨htwo,hpow⟩
  · simp [hs]
  have hf : u (N ω) ≠ ∞ := hfin.ne
  have htwr : (2:ℝ) ≤ (u (N ω)).toReal := by simpa using ENNReal.toReal_mono hf htwo
  have hratio := markPsi_ratio_monotone hα (show (2:ℝ) ∈ Ici 1 by norm_num)
    (mem_Ici.mpr ((by norm_num : (1:ℝ) ≤ 2).trans htwr)) htwr
  have hreal := (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < (u (N ω)).toReal) α)).mp hratio
  rw [ENNReal.ofReal_mul (markPsi_constant_pos hα).le,← ENNReal.ofReal_rpow_of_nonneg hc.le hα0.le,mul_assoc]
  apply (mul_le_mul' le_rfl hpow).trans
  apply le_trans _ (ENNReal.ofReal_le_ofReal hreal)
  rw [ENNReal.ofReal_mul (markPsi_constant_pos hα).le,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
    ENNReal.ofReal_toReal hf]

end Configuration
end StablePAM.SectionFour
