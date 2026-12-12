import StablePAM.Blocks.ThinSet
import StablePAM.Windows.WeightedFieldIntegral
import StablePAM.Blocks.SpatialRestrictedChains
import StablePAM.Solution.MildSmall
import StablePAM.Solution.MildEq

/-! The conditional localization estimate for spatial integrals of the full PAM field. -/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Topology ENNReal
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t L : ℝ}

/-- Gaussian localization in a spatial integral of the limiting solution. -/
theorem full_spatial_projection_error (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    (ha2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hb : 0 ≤ β) (ht : 0 < t) (hL : 0 ≤ L)
    {E U : Set (Fin d → ℝ)} (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hinside : ∀ x ∈ E, ∀ y, (∀ i, |y i-x i|<L) → y∈U)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) (hgi : IntegrableOn g E) :
    let X := fun ω => ∫ x in E, g x * (uStar α β (N ω) (t,x)-1)
    let m := MeasurableSpace.comap (fun ω => (N ω).restrict (spatialAtomSet U)) inferInstance
    (∫ ω, |X ω-P[X | m] ω| ∂P) ≤ 4*(d:ℝ)*Real.exp (-(L^2)/(2*t)) * ∫ x in E, |g x| := by
  classical
  let W : Measure (Fin d → ℝ) := volume.restrict E
  let A := spatialAtomSet U
  let n (ω : Ω) := (N ω).restrict A
  have hmA := measurableSet_spatialAtomSet hU
  have hn : Measurable n := (measurable_restrict_measure hmA).comp N.measurable
  let m := MeasurableSpace.comap n inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := hn.comap_le
  let U₀ x (ω : Ω) := uStar α β (N ω) (t,x)
  let V a x (ω : Ω) := (cutVer α β a (N ω) (t,x)).toReal
  let Z a x (ω : Ω) := (cutVer α β a (n ω) (t,x)).toReal
  let I (f : (Fin d → ℝ) → Ω → ℝ) (ω : Ω) := ∫ x, g x * (f x ω-1) ∂W
  let B := 2*(d:ℝ)*Real.exp (-(L^2)/(2*t))
  let H a (x : Fin d → ℝ) := (∫⁻ ω, Dfun α β a (N ω) (t,x) ∂P).toReal
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hUm : Measurable (uncurry U₀) := (measurable_uStar α β).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))
  have hVm (a : ℝ) : Measurable (uncurry (V a)) := ((measurable_cutVer α β a).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))).ennreal_toReal
  have hZm (a : ℝ) : Measurable (uncurry (Z a)) := ((measurable_cutVer α β a).comp ((measurable_const.prodMk measurable_fst).prodMk (hn.comp measurable_snd))).ennreal_toReal
  have hZI (a : ℝ) : StronglyMeasurable[m] (I (Z a)) := by
    let k (v : Measure (Atom (Fin d → ℝ))) := ∫ x, g x*((cutVer α β a v (t,x)).toReal-1) ∂W
    have hk : Measurable (fun v : (Fin d → ℝ) × Measure (Atom (Fin d → ℝ)) => g v.1*((cutVer α β a v.2 (t,v.1)).toReal-1)) :=
      (hg.comp measurable_fst).mul (((measurable_cutVer α β a).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).ennreal_toReal.sub measurable_const)
    have h : Measurable k := hk.stronglyMeasurable.integral_prod_left'.measurable
    exact (h.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hUi (x) : Integrable (U₀ x) P := (tendsto_cutoffSolTop hN ha ha2 hd hb (t,x) ht.le).2.1.congr ((ae_uStar_eq hN ha hb (q := (t,x)) ht.le).mono fun _ h => h.symm)
  have hUM (x) : ∫ ω, U₀ x ω ∂P = 1 := (integral_congr_ae (ae_uStar_eq hN ha hb (q := (t,x)) ht.le)).trans (tendsto_cutoffSolTop hN ha ha2 hd hb (t,x) ht.le).2.2.2
  have hcut (a x) (ha' : 0 < a) : Integrable (V a x) P ∧ Integrable (Z a x) P ∧ (∫ ω, Z a x ω ∂P) ≤ 1 := by
    let D (ω : Ω) := cutVer α β a (N ω) (t,x)
    let D' (ω : Ω) := cutVer α β a (n ω) (t,x)
    have hD : Measurable D := (measurable_cutVer α β a).comp (measurable_const.prodMk N.measurable)
    have hD' : Measurable D' := (measurable_cutVer α β a).comp (measurable_const.prodMk hn)
    have h₁ : (∫⁻ ω, D ω ∂P) ≤ 1 := lintegral_cutVer_le hN ha hb ha' t x ht.le
    have h₂ : (∫⁻ ω, D' ω ∂P) ≤ 1 := (lintegral_mono_ae (show D' ≤ᵐ[P] D by
      filter_upwards [ae_finitize_restrict hN A, ae_cutVer_eq (β := β) hN] with ω hω hω'
      change cutVer α β a ((N ω).restrict A) (t,x) ≤ cutVer α β a (N ω) (t,x)
      rw [hω']; unfold cutVer; rw [hω]; exact cutoffSolTop_restrict_spatial_le α β a (N ω) U (t,x))).trans h₁
    have hf₁ := ne_top_of_le_ne_top ENNReal.one_ne_top h₁
    have hf₂ := ne_top_of_le_ne_top ENNReal.one_ne_top h₂
    refine ⟨integrable_toReal_of_lintegral_ne_top hD.aemeasurable hf₁,integrable_toReal_of_lintegral_ne_top hD'.aemeasurable hf₂,?_⟩
    change (∫ ω, (D' ω).toReal ∂P) ≤ 1
    rw [integral_toReal hD'.aemeasurable (ae_lt_top hD' hf₂)]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h₂
  have wprod {f : (Fin d → ℝ) → Ω → ℝ} (hf : Measurable (uncurry f)) (hi : ∀ x, Integrable (f x) P)
      (hpos : ∀ x ω, 0 ≤ f x ω) (hmean : ∀ x, (∫ ω, f x ω ∂P) ≤ 1) :
      Integrable (fun v : (Fin d → ℝ) × Ω => g v.1 * (f v.1 v.2-1)) (W.prod P) :=
    weighted_field_integrable (F := fun x ω => f x ω-1) (hf.sub measurable_const) (fun x => (hi x).sub (integrable_const _))
      (fun x => centered_field_L1 (hi x) (hpos x) (hmean x)) hg hgi
  have hUW := wprod hUm hUi (fun _ _ => uStar_nonneg ..) (fun x => (hUM x).le)
  have hHm (a) : Measurable (H a) := (((measurable_Dfun_kernel (N := N) α β a).comp (by fun_prop : Measurable fun v : (Fin d → ℝ) × Ω => ((t,v.1),v.2))).lintegral_prod_right').ennreal_toReal
  have hHle (a) (h : 0 < a) (x) : H a x ≤ 2 := by
    exact (ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ∞) (lintegral_Dfun_le hN ha ha2 hd hb h t x ht.le)).trans_eq (by norm_num)
  have hWH (a) (ha' : 0 < a) : Integrable (fun x => |g x| * H a x) W :=
    (hgi.abs.mul_const 2).mono' (((continuous_abs.measurable.comp hg).mul (hHm a)).aestronglyMeasurable) (ae_of_all _ fun x => by simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (abs_nonneg _),abs_of_nonneg (show 0 ≤ H a x from ENNReal.toReal_nonneg)]; exact mul_le_mul_of_nonneg_left (hHle a ha' x) (abs_nonneg _))
  have hlim : Tendsto (fun a => ∫ x, |g x| *H a x ∂W) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := W) (l := 𝓝[>] (0:ℝ)) (F := fun a x => |g x| *H a x) (f := fun _ => 0) (fun x => |g x| *2)
      (Eventually.of_forall fun a => ((continuous_abs.measurable.comp hg).mul (hHm a)).aestronglyMeasurable) ?_ (hgi.abs.mul_const 2) ?_
    · simpa using h
    · filter_upwards [self_mem_nhdsWithin] with a ha'
      exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]; exact mul_le_mul_of_nonneg_left (hHle a ha' x) (abs_nonneg _)
    · apply ae_of_all; intro x
      simpa [H] using (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lintegral_Dfun hN ha ha2 hd hb t x ht.le)).const_mul |g x|)
  have hstep (a) (ha' : 0 < a) : (∫ ω, |I U₀ ω-P[I U₀|m] ω| ∂P) ≤ 2*((∫ x, |g x| *H a x ∂W) + B*∫ x, |g x| ∂W) := by
    have hZW := wprod (hZm a) (fun x => (hcut a x ha').2.1) (fun _ _ => ENNReal.toReal_nonneg) (fun x => (hcut a x ha').2.2)
    have hpt (x) (hx : x ∈ E) : (∫ ω, |U₀ x ω-Z a x ω| ∂P) ≤ H a x+B := by
      have h1 : (∫ ω, |U₀ x ω-V a x ω| ∂P) = H a x := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg (U₀ x ω-V a x ω)) (continuous_abs.measurable.comp ((hUm.comp (measurable_const.prodMk measurable_id)).sub ((hVm a).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable]
        simp only [H,U₀,V,Dfun,Real.eNorm_eq_ofReal_abs]
      have h2 : (∫ ω, |V a x ω-Z a x ω| ∂P) ≤ B := by
        apply le_trans (le_of_eq (integral_congr_ae (g := fun ω => |(cutoffSolTop α β a (N ω) (t,x)).toReal - (cutoffSolTop α β a ((N ω).restrict A) (t,x)).toReal|) ?_))
        · exact integral_abs_cutoffSolTop_restrict_spatial_le hN ha hb ha' ht hL hU (hinside x hx)
        · filter_upwards [ae_cutVer_eq (β := β) hN,ae_finitize_restrict hN A] with ω h1 h2
          dsimp only [V,Z,n]; rw [h1]; unfold cutVer; rw [h2]
      have hu := hUi x
      obtain ⟨hv,hz,_⟩ := hcut a x ha'
      calc
        _ ≤ ∫ ω, |U₀ x ω - V a x ω| + |V a x ω-Z a x ω| ∂P := integral_mono (hu.sub hz).abs ((hu.sub hv).abs.add (hv.sub hz).abs) (fun ω => abs_sub_le _ _ _)
        _ ≤ _ := by rw [integral_add (f := fun ω => |U₀ x ω-V a x ω|) (g := fun ω => |V a x ω-Z a x ω|) (hu.sub hv).abs (hv.sub hz).abs,h1]; linarith
    have herr := spatial_mean_abs_difference_le (F := fun x ω => g x*(U₀ x ω-1)) (G := fun x ω => g x*(Z a x ω-1)) hUW hZW
    have hpoint : ∀ x ω, |g x*(U₀ x ω-1)-g x*(Z a x ω-1)| = |g x| * |U₀ x ω-Z a x ω| := fun x ω => by rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul]
    have herr' := integral_abs_sub_condExp_le_two (m := m) hm hUW.integral_prod_right hZW.integral_prod_right (hZI a)
    apply herr'.trans (mul_le_mul_of_nonneg_left (herr.trans ?_) (by norm_num))
    have hInt := (hUW.sub hZW).abs.integral_prod_left
    have hI2 : Integrable (fun x => |g x| *H a x + B*|g x|) W := (hWH a ha').add (hgi.abs.const_mul B)
    have hcomp : (∫ x, ∫ ω, |g x*(U₀ x ω-1)-g x*(Z a x ω-1)| ∂P ∂W) ≤ ∫ x, |g x| *H a x+B*|g x| ∂W := by
      apply integral_mono_ae hInt hI2
      filter_upwards [ae_restrict_mem (μ := volume) hE] with x hx
      change (∫ ω, |g x*(U₀ x ω-1)-g x*(Z a x ω-1)| ∂P) ≤ _
      simp_rw [hpoint,integral_const_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hpt x hx) (abs_nonneg (g x))]
    exact hcomp.trans_eq (by rw [integral_add (hWH a ha') (hgi.abs.const_mul B),integral_const_mul])
  have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ∫ ω, |I U₀ ω-P[I U₀|m] ω| ∂P)) ((hlim.add_const (B*∫ x, |g x| ∂W)).const_mul 2) (by filter_upwards [self_mem_nhdsWithin] with a ha using hstep a ha)
  convert hh using 1; dsimp [B,W]; ring

end StablePAM
