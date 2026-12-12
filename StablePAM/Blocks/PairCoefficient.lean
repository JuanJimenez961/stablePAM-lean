import StablePAM.Blocks.TwoLargeAtomsLimit
import StablePAM.Solution.KernelIndependence

/-! Joint measurability, dependence on the small marks and the coefficient at the
specific geometric cutoffs of Section 5. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM
variable {d : ℕ} {T : Type*} [MeasurableSpace T]
private abbrev A (d : ℕ) := Atom (Fin d → ℝ)

theorem measurable_pairCutoffCoefficient (N : Kernel T (A d)) [IsSFiniteKernel N]
    (α β a t : ℝ) (B : Measure (Fin d → ℝ)) [SFinite B] {p v : T → A d}
    (hp : Measurable p) (hv : Measurable v) :
    Measurable (fun z => pairCutoffCoefficient α β a t B (N z) (p z) (v z)) := by
  let π := fun e : A d => (e.1,e.2.1)
  have mπ : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let K := fun z : (((ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ))) × T) => solK heat (weight β a 1) (mass α β a 1) (N z.2) z.1.1 z.1.2
  have mK : Measurable K := measurable_solK_kernel heat _ measurable_heat (measurable_weight ..) _ N
  have mF := (measurable_cutoffSol (α := α) (β := β) (a := a) (b := 1) (N := N)).comp ((mπ.comp hp).prodMk measurable_id)
  have mH := mK.comp (((mπ.comp hp).prodMk (mπ.comp hv)).prodMk measurable_id)
  have mG : Measurable (fun z : T × (Fin d → ℝ) => K ((π (v z.1),(t,z.2)),z.1)) :=
    mK.comp ((((mπ.comp hv).comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
  exact (measurable_const.mul (mF.mul mH)).mul (mG.lintegral_prod_right' (ν := B))

theorem measurable_pairLimitCoefficient (N : Kernel T (A d)) [IsSFiniteKernel N]
    (α β t : ℝ) (a : ℕ → ℝ) (B : Measure (Fin d → ℝ)) [SFinite B] {p v : T → A d}
    (hp : Measurable p) (hv : Measurable v) :
    Measurable (fun z => pairLimitCoefficient α β t a B (N z) (p z) (v z)) :=
  (Measurable.liminf fun k => measurable_pairCutoffCoefficient N α β (a k) t B hp hv).ennreal_toReal

private theorem sol_small_restrict (g : (ℝ × (Fin d → ℝ)) → ℝ≥0∞) (s α β a : ℝ) (ha : 0≤a)
    (n : Measure (A d)) (q : (ℝ × (Fin d → ℝ))) :
    sol heat (weight β a 1) s g (mass α β a 1) (n.restrict (markSet (Ioc 0 1))) q =
    sol heat (weight β a 1) s g (mass α β a 1) n q := by
  change sol heat ((Ioc a 1).indicator (weightAll β)) _ _ _ _ _ = sol heat ((Ioc a 1).indicator (weightAll β)) _ _ _ _ _
  rw [sol_indicator heat _ s g measurableSet_Ioc,sol_indicator heat _ s g measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (show markSet (Ioc a 1) ⊆ markSet (Ioc 0 1) from fun _ h => ⟨ha.trans_lt h.1,h.2⟩)]

theorem pairLimitCoefficient_small_restrict (α β t : ℝ) (a : ℕ → ℝ) (ha : ∀ k,0≤a k)
    (B : Measure (Fin d → ℝ)) (n : Measure (A d)) (p v : A d) :
    pairLimitCoefficient α β t a B (n.restrict (markSet (Ioc 0 1))) p v =
    pairLimitCoefficient α β t a B n p v := by
  simp only [pairLimitCoefficient,pairCutoffCoefficient,cutoffSol,cutoffKernel,sol_small_restrict _ _ _ _ _ (ha _)]

/-- One jointly measurable function of the two atoms and the small-mark configuration
represents the entire coefficient field on a single event. -/
theorem exists_small_pairCoefficient {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (A d)} [IsSFiniteKernel N] {α : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (β t : ℝ) (a : ℕ → ℝ) (ha : ∀ k,0≤a k) (B : Measure (Fin d → ℝ)) [SFinite B] :
    ∃ F : ((A d × A d) × Measure (A d)) → ℝ, Measurable F ∧
    ∀ᵐ ω ∂P, ∀ p v, F ((p,v),(N ω).restrict (markSet (Ioc 0 1))) =
        pairLimitCoefficient α β t a B (N ω) p v := by
  let S : Set (A d) := markSet (Ioc 0 1)
  have hS : MeasurableSet S := measurableSet_markSet measurableSet_Ioc
  let K := finitize ((intensity d α).restrict S)
  let J : Kernel ((A d × A d) × Measure (A d)) (A d) := K.comap Prod.snd measurable_snd
  refine ⟨fun z => pairLimitCoefficient α β t a B (J z) z.1.1 z.1.2,
    measurable_pairLimitCoefficient J α β t a B (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst),?_⟩
  filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hS)] with ω he
  intro p v
  change pairLimitCoefficient α β t a B (K ((N ω).restrict S)) p v = _
  change K ((N ω).restrict S) = (N ω).restrict S at he
  rw [he]
  exact pairLimitCoefficient_small_restrict α β t a ha B (N ω) p v

/-- The whole coefficient field, including every choice of the two atom locations,
is independent of the large-mark configuration. -/
theorem indepFun_pairLimitCoefficient_large {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (A d)} [IsSFiniteKernel N] {α : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (β t : ℝ) (a : ℕ → ℝ) (ha : ∀ k,0≤a k) (B : Measure (Fin d → ℝ)) [SFinite B] :
    IndepFun (fun ω (k : A d × A d) => pairLimitCoefficient α β t a B (N ω) k.1 k.2)
      (fun ω => (N ω).restrict (markSet (Ioi 1))) P := by
  obtain ⟨F,hF,he⟩ := exists_small_pairCoefficient hN β t a ha B
  have hind := indepFun_restrict_config hN (measurableSet_markSet (measurableSet_Ioc (a := (0:ℝ)) (b := 1)))
    (measurableSet_markSet (measurableSet_Ioi (a := (1:ℝ)))) (Set.disjoint_left.mpr (fun _ hx hy => hy.not_ge hx.2))
  let G := fun (m : Measure (A d)) (k : A d × A d) => F (k,m)
  have hG : Measurable G := Measurable.of_eval (fun k => hF.comp (measurable_const.prodMk measurable_id))
  apply (hind.comp hG measurable_id).congr _ EventuallyEq.rfl
  filter_upwards [he] with ω hω
  exact funext (fun k => hω k.1 k.2)

noncomputable def pairDyadicCutoff (α p : ℝ) (j : ℕ) : ℝ := ((2:ℝ)^(-p/(p-α)))^j

theorem pairDyadicCutoff_eq (α p : ℝ) (j : ℕ) :
    pairDyadicCutoff α p j = (2:ℝ)^(-(j:ℝ)*p/(p-α)) := by
  rw [pairDyadicCutoff,← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  ring

theorem ae_fullSpatialMass_two_atoms_dyadic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (A d)} [IsSFiniteKernel N] {α β t p : ℝ} (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) (hp : α<p)
    (B : Measure (Fin d → ℝ)) [IsFiniteMeasure B] :
    ∀ᵐ ω ∂P, ∀ e f : A d, 1≤N ω {e} → 1≤N ω {f} → 1<e.2.2 → 1<f.2.2 → 0<e.1 → e.1<f.1 → f.1<t →
    β^2*e.2.2*f.2.2 * pairLimitCoefficient α β t (pairDyadicCutoff α p) B (N ω) e f ≤ ∫ x,uStar α β (N ω) (t,x) ∂B := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hb : 0 < (2:ℝ)^(-p/(p-α)) := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : (2:ℝ)^(-p/(p-α)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (neg_neg_of_pos hp0) (sub_pos.mpr hp))
  apply ae_fullSpatialMass_two_large_atoms hN ha ha2 hd hβ ht B
    (fun k => pow_pos hb k) (fun k => pow_le_one₀ hb.le hb1.le)
    (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1)
  exact pow_le_pow_of_le_one hb.le hb1.le (Nat.le_succ _)

end StablePAM
