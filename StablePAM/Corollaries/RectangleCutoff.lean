import StablePAM.Corollaries.RectangleWindow

/-! Lower-cutoff convergence and the upper-cutoff tail of rectangular field averages. -/
open MeasureTheory ProbabilityTheory Set Filter Function ENNReal
open scoped Topology
namespace StablePAM.SectionFour
open WindowFubini
attribute [local irreducible] cutoffSol cutoffSolTop
variable {d : ℕ} (l u : Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (WindowAtom d)} [IsSFiniteKernel N] {α β a b R t : ℝ}

private theorem field_product_integrable {Y : (Fin d → ℝ) → Ω → ℝ} (hY : Measurable (uncurry Y))
    (hmean : ∀ x, (∫⁻ ω, ‖Y x ω‖ₑ ∂P) ≤ 1) :
    Integrable (uncurry Y) ((rectangleMeasure l u R).prod P) := by
  refine ⟨hY.aestronglyMeasurable,?_⟩
  change (∫⁻ z, ‖Y z.1 z.2‖ₑ ∂(rectangleMeasure l u R).prod P) < ∞
  rw [lintegral_prod _ (show Measurable (fun z : (Fin d → ℝ) × Ω => ‖Y z.1 z.2‖ₑ) from hY.eNorm).aemeasurable]
  exact (lintegral_mono hmean).trans_lt (by simp)

private theorem full_field_product (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    Integrable (fun z : (Fin d → ℝ) × Ω => uStar α β (N z.2) (t,z.1)) ((rectangleMeasure l u R).prod P) := by
  apply field_product_integrable l u (Y := fun x ω => uStar α β (N ω) (t,x))
    ((measurable_uStar α β).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd)))
  intro x
  simp_rw [Real.eNorm_eq_ofReal (uStar_nonneg _ _ _ _)]
  exact (lintegral_uStar_eq hN hα hα2 hd hβ t x ht).le

theorem integrable_rectangleFullAverage (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α) (hα2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    Integrable (fun ω => rectangleFullAverage l u α β R t (N ω)) P :=
  (((full_field_product l u (R := R) hN hα hα2 hd hβ ht).sub (integrable_const 1)).integral_prod_right).const_mul _

theorem measurable_rectangleFullAverage :
    Measurable fun ω => rectangleFullAverage l u α β R t (N ω) := by
  have h := (measurable_uStar α β (d := d)).comp
    (by exact ((measurable_const.prodMk measurable_snd).prodMk (N.measurable.comp measurable_fst)) :
      Measurable fun v : Ω × (Fin d → ℝ) => ((t,v.2),N v.1))
  exact measurable_const.mul ((h.sub measurable_const).stronglyMeasurable.integral_prod_right'.measurable)

theorem integrable_rectangleCutoffAverage (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) :
    Integrable (fun ω => rectangleCutoffAverage l u α β a b R t (N ω)) P := by
  have hm := (measurable_cutoffSol (α := α) (β := β) (a := a) (b := b) (N := N)).comp
    (by fun_prop : Measurable fun v : (Fin d → ℝ) × Ω => ((t,v.1),v.2))
  have hi : Integrable (fun v : (Fin d → ℝ) × Ω => (cutoffSol α β a b (N v.2) (t,v.1)).toReal)
      ((rectangleMeasure l u R).prod P) := by
    apply field_product_integrable l u (Y := fun x ω => (cutoffSol α β a b (N ω) (t,x)).toReal) hm.ennreal_toReal
    intro x
    simp only [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact (lintegral_mono fun ω => ENNReal.ofReal_toReal_le (a := cutoffSol α β a b (N ω) (t,x))).trans
      (lintegral_cutoffSol hN hα hβ ha hab ht x).le
  exact ((hi.sub (integrable_const 1)).integral_prod_right).const_mul _

private theorem mean_abs_sub_integrals {Y Z : (Fin d → ℝ) → Ω → ℝ}
    (hi : Integrable (uncurry Y) ((rectangleMeasure l u R).prod P))
    (hj : Integrable (uncurry Z) ((rectangleMeasure l u R).prod P)) :
    (∫ ω, |(∫ x, Y x ω ∂rectangleMeasure l u R) - ∫ x, Z x ω ∂rectangleMeasure l u R| ∂P) ≤
      ∫ x, ∫ ω, |Y x ω-Z x ω| ∂P ∂rectangleMeasure l u R := by
  let D := fun (x : Fin d → ℝ) (ω : Ω) => |Y x ω-Z x ω|
  have hD : Integrable (uncurry D) ((rectangleMeasure l u R).prod P) := (hi.sub hj).abs
  have hb : ∀ᵐ ω ∂P, |(∫ x, Y x ω ∂rectangleMeasure l u R) - ∫ x, Z x ω ∂rectangleMeasure l u R| ≤
      ∫ x, D x ω ∂rectangleMeasure l u R := by
    filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with ω hY hZ
    rw [← integral_sub (f := fun x => Y x ω) (g := fun x => Z x ω) hY hZ]
    exact abs_integral_le_integral_abs
  exact (integral_mono_ae (hi.integral_prod_right.sub hj.integral_prod_right).abs
    hD.integral_prod_right hb).trans_eq (integral_integral_swap hD).symm

/-- The normalized mean of the lower-cutoff error integrated over the window. -/
noncomputable def rectSmallMarkError (l u : Fin d → ℝ) (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α β R t a : ℝ) : ℝ :=
  R^(-(d:ℝ)/α)/β * ∫ x, (∫⁻ ω, Dfun α β a (N ω) (t,x) ∂P).toReal ∂rectangleMeasure l u R

/-- All real lower cutoffs tend to zero in the integrated error term. -/
theorem rectSmallMarkError_tendsto (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    Tendsto (rectSmallMarkError l u N P α β R t) (𝓝[>] 0) (𝓝 0) := by
  let F := fun a (x : Fin d → ℝ) => (∫⁻ ω, Dfun α β a (N ω) (t,x) ∂P).toReal
  have hme (a : ℝ) : Measurable (F a) := (((measurable_Dfun_kernel (N := N) α β a).comp
    (by fun_prop : Measurable fun z : (Fin d → ℝ) × Ω => ((t,z.1),z.2))).lintegral_prod_right').ennreal_toReal
  have hc : Tendsto (fun a => ∫ x, F a x ∂rectangleMeasure l u R) (𝓝[>] 0) (𝓝 0) := by
    have hp := tendsto_integral_filter_of_dominated_convergence (μ := rectangleMeasure l u R) (l := 𝓝[>] (0:ℝ)) (F := F) (f := fun _ => 0)
      (fun _ => (2:ℝ)) (Eventually.of_forall fun a => (hme a).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · simpa using hp
    · filter_upwards [self_mem_nhdsWithin] with a ha
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F a x from ENNReal.toReal_nonneg)]
      exact (ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ∞)
        (lintegral_Dfun_le hN hα hα2 hd hβ ha t x ht)).trans_eq (by norm_num)
    · refine ae_of_all _ fun x => ?_
      simpa only [F,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lintegral_Dfun hN hα hα2 hd hβ t x ht)
  change Tendsto (fun a => (R^(-(d:ℝ)/α)/β) * ∫ x, F a x ∂rectangleMeasure l u R) _ _
  simpa only [mul_zero] using hc.const_mul (R^(-(d:ℝ)/α)/β)

/-- The manuscript cutoff-removal estimate, with its vanishing error defined explicitly. -/
theorem rectangleAverage_cutoff_error (hl : l ≤ u) (hN : SatisfiesMecke N P (intensity d α)) (hα : 1 < α)
    (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 < β) (hR : 0 < R)
    (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b) :
    (∫ ω, |rectangleFullAverage l u α β R t (N ω) - rectangleCutoffAverage l u α β a b R t (N ω)| ∂P) ≤
    rectSmallMarkError l u N P α β R t a +
    (2*rectangleVolume l u*α*t/(α-1)) * (R^((d:ℝ)/α)/b)^(α-1) := by
  let W := rectangleMeasure l u R
  let k := R^(-(d:ℝ)/α)/β
  have hk : 0 ≤ k := div_nonneg (Real.rpow_nonneg hR.le _) hβ.le
  let U := fun x ω => uStar α β (N ω) (t,x)
  let V := fun x ω => (cutoffSolTop α β a (N ω) (t,x)).toReal
  let Z := fun x ω => (cutoffSol α β a b (N ω) (t,x)).toReal
  have hmV : Measurable fun v : (Fin d → ℝ) × Ω => cutoffSolTop α β a (N v.2) (t,v.1) := measurable_cutoffSolTop.comp (by fun_prop : Measurable fun v : (Fin d → ℝ) × Ω => ((t,v.1),v.2))
  have hmZ : Measurable fun v : (Fin d → ℝ) × Ω => cutoffSol α β a b (N v.2) (t,v.1) := measurable_cutoffSol.comp (by fun_prop : Measurable fun v : (Fin d → ℝ) × Ω => ((t,v.1),v.2))
  have hU : Integrable (uncurry U) (W.prod P) := full_field_product l u hN hα hα2 hd hβ.le ht
  have hV : Integrable (uncurry V) (W.prod P) := by
    apply field_product_integrable l u hmV.ennreal_toReal; intro x
    simp only [V,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact (lintegral_mono fun ω => ENNReal.ofReal_toReal_le (a := cutoffSolTop α β a (N ω) (t,x))).trans
      (lintegral_cutoffSolTop hN hα hβ.le ha ht x).le
  have hZ : Integrable (uncurry Z) (W.prod P) := by
    apply field_product_integrable l u hmZ.ennreal_toReal; intro x
    simp only [Z,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact (lintegral_mono fun ω => ENNReal.ofReal_toReal_le (a := cutoffSol α β a b (N ω) (t,x))).trans
      (lintegral_cutoffSol hN hα hβ.le ha hab ht x).le
  let F := fun x => (∫⁻ ω, Dfun α β a (N ω) (t,x) ∂P).toReal
  let B := 2*α*β*t/(α-1)*b^(1-α)
  have hFmeas : Measurable F := (((measurable_Dfun_kernel (N := N) α β a).comp
    (by fun_prop : Measurable fun v : (Fin d → ℝ) × Ω => ((t,v.1),v.2))).lintegral_prod_right').ennreal_toReal
  have hFint : Integrable F W := (integrable_const (2:ℝ)).mono' hFmeas.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F x from ENNReal.toReal_nonneg)]
      exact (ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ∞)
        (lintegral_Dfun_le hN hα hα2 hd hβ.le ha t x ht)).trans_eq (by norm_num))
  have hUV (x) : (∫ ω, |U x ω-V x ω| ∂P) = F x := by
    have hmU : Measurable (U x) := (measurable_uStar α β).comp (measurable_const.prodMk N.measurable)
    have hv := (hmV.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (x,ω))).ennreal_toReal
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => abs_nonneg (U x ω-V x ω)))
      (continuous_abs.measurable.comp (hmU.sub hv)).aestronglyMeasurable]
    apply congrArg ENNReal.toReal; apply lintegral_congr_ae
    filter_upwards [ae_cutVer_eq (β := β) hN] with ω hω
    simp only [Dfun,hω,Real.eNorm_eq_ofReal_abs,U,V]
  have hpt : ∀ᵐ x ∂W, (∫ ω, |U x ω - Z x ω| ∂P) ≤ F x+B := by
    filter_upwards [hU.prod_right_ae,hV.prod_right_ae,hZ.prod_right_ae] with x hu hv hz
    change Integrable (U x) P at hu
    change Integrable (V x) P at hv
    change Integrable (Z x) P at hz
    apply (integral_mono ((hu.sub hz).abs) ((hu.sub hv).abs.add (hv.sub hz).abs)
      (fun ω => abs_sub_le (U x ω) (V x ω) (Z x ω))).trans
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [integral_add (f := fun ω => |U x ω-V x ω|) (g := fun ω => |V x ω-Z x ω|) (hu.sub hv).abs (hv.sub hz).abs,hUV]
    exact add_le_add le_rfl (integral_abs_cutoffSolTop_sub_le hN hα hβ.le ha hab ht x)
  have habs : (∫ ω, |rectangleFullAverage l u α β R t (N ω) - rectangleCutoffAverage l u α β a b R t (N ω)| ∂P) =
      k*∫ ω, |(∫ x, U x ω ∂W) - ∫ x, Z x ω ∂W| ∂P := by
    rw [← integral_const_mul]; apply integral_congr_ae
    filter_upwards [hU.prod_left_ae,hZ.prod_left_ae] with ω hu hz
    change |k*(∫ x, U x ω-1 ∂W)-k*(∫ x, Z x ω-1 ∂W)| = _
    rw [integral_sub (f := fun x => U x ω) (g := fun _ => 1) hu (integrable_const _),
      integral_sub (f := fun x => Z x ω) (g := fun _ => 1) hz (integrable_const _),
      ←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg hk]
  rw [habs]
  have hi : Integrable (fun x => ∫ ω, |U x ω-Z x ω| ∂P) W := (hU.sub hZ).abs.integral_prod_left
  have hbound := integral_mono_ae hi (hFint.add (integrable_const B)) hpt
  simp only [Pi.add_apply] at hbound
  rw [integral_add (f := F) (g := fun _ => B) hFint (integrable_const B),integral_const,smul_eq_mul] at hbound
  apply (mul_le_mul_of_nonneg_left ((mean_abs_sub_integrals l u hU hZ).trans hbound) hk).trans_eq
  change k*((∫ x, F x ∂W)+W.real univ*B) = k*(∫ x, F x ∂W)+_
  rw [mul_add]; congr 1
  rw [show W.real univ = R^d*rectangleVolume l u from by
    rw [Measure.real,show W univ = _ from Measure.restrict_apply_univ (scaledRectangle l u R),volume_scaledRectangle l u hl hR.le,ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR.le _) (rectangleVolume_nonneg l u hl))]]
  have hb := ha.trans_le hab
  dsimp only [k,B]
  rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hb.le,← Real.rpow_mul hR.le,
    show 1-α = -(α-1) by ring,Real.rpow_neg hb.le,
    ← Real.rpow_natCast R, show (-(d:ℝ)/α) = -((d:ℝ)/α) by ring,Real.rpow_neg hR.le]
  have hr : R^(d:ℝ) = R^((d:ℝ)/α)*R^((d:ℝ)/α*(α-1)) := by
    rw [← Real.rpow_add hR]; congr 1; field_simp; ring
  rw [hr]; field_simp [hβ.ne', (Real.rpow_pos_of_pos hR ((d:ℝ)/α)).ne']

end StablePAM.SectionFour
