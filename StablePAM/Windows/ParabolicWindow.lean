import StablePAM.Windows.ParabolicDilation
import StablePAM.Main.WindowWeakConvergence

/-! Covariance of the full solution and its normalized spatial average under parabolic dilation. -/
open MeasureTheory ProbabilityTheory Set Filter ENNReal Function
open scoped Topology
namespace StablePAM
open WindowFubini
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β k w R t : ℝ}

theorem satisfiesMecke_parabolic (hN : SatisfiesMecke N P (intensity d α)) (hα : 0≤α)
    (hk : 0<k) (hw : 0<w) (hwα : w^α=k^(d+2)) :
    SatisfiesMecke (N.map (parabolicAtom d hk hw)) P (intensity d α) := by
  simpa only [intensity_map_parabolicAtom hα hk hw hwα] using satisfiesMecke_map hN (parabolicAtom d hk hw)

/-- The full cutoff limit transforms almost surely at every fixed nonnegative time and location. -/
theorem ae_uStar_parabolic (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hk : 0<k) (hw : 0<w) (hwα : w^α=k^(d+2))
    (hβ : 0≤β) (ht : 0≤t) (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, uStar α (k^d/w*β) ((N.map (parabolicAtom d hk hw)) ω) (k^2*t,k • x) = uStar α β (N ω) (t,x) := by
  let N' := N.map (parabolicAtom d hk hw)
  have hN' := satisfiesMecke_parabolic hN (zero_lt_one.trans hα).le hk hw hwα
  have hβ' : 0≤k^d/w*β := by positivity
  have ht' : 0≤k^2*t := by positivity
  have hi := (tendsto_cutoffSolTop hN hα hα2 hd hβ (t,x) ht).1
  have hj := (tendsto_cutoffSolTop hN' hα hα2 hd hβ' (k^2*t,k • x) ht').1
  have hcrit : Tendsto (fun a : ℝ => w*a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    rotate_left
    · filter_upwards [self_mem_nhdsWithin] with a ha using mul_pos hw ha
    simpa only [mul_zero,id_eq] using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul w
  have h₁ : TendstoInMeasure P (fun a ω => (cutoffSolTop α β a (N ω) (t,x)).toReal)
      (𝓝[>] 0) (solLimit N α β P (t,x)) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := (1:ℝ≥0∞)) one_ne_zero (by simp) hi
  have h₂ : TendstoInMeasure P (fun a ω => (cutoffSolTop α (k^d/w*β) (w*a) (N' ω) (k^2*t,k • x)).toReal)
      (𝓝[>] 0) (solLimit N' α (k^d/w*β) P (k^2*t,k • x)) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := (1:ℝ≥0∞)) one_ne_zero (by simp) (hj.comp hcrit)
  have he := tendstoInMeasure_ae_unique (TendstoInMeasure.congr' (f' := fun a ω => (cutoffSolTop α β a (N ω) (t,x)).toReal)
    (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      apply ae_of_all; intro ω
      dsimp only [N',Kernel.map_apply _ (parabolicAtom d hk hw).measurable]
      rw [Kernel.map_apply _ (parabolicAtom d hk hw).measurable]; exact congrArg ENNReal.toReal (cutoffSolTop_parabolic hk hw hwα ha (N ω) (t,x))) EventuallyEq.rfl h₂) h₁
  filter_upwards [he,ae_uStar_eq hN' hα hβ' (q := (k^2*t,k • x)) ht',ae_uStar_eq hN hα hβ (q := (t,x)) ht] with ω h h₁ h₂
  exact h₁.trans (h.trans h₂.symm)

theorem boxMeasure_map_spaceScale (d : ℕ) (R : ℝ) {k : ℝ} (hk : 0<k) :
    (boxMeasure d R).map (k • ·) = ENNReal.ofReal ((k^d)⁻¹) • boxMeasure d (k*R) := by
  have hpre : (fun x : Fin d → ℝ => k • x) ⁻¹' Icc (fun _ => -(k*R)) (fun _ => k*R) =
      Icc (fun _ => -R) (fun _ => R) := by
    ext x
    change ((∀ i, -(k*R)≤k*x i) ∧ ∀ i, k*x i≤k*R) ↔ ((∀ i,-R≤x i) ∧ ∀ i,x i≤R)
    simp [← mul_neg,mul_le_mul_iff_right₀ hk]
  rw [boxMeasure,← hpre,← Measure.restrict_map (measurable_const_smul _) measurableSet_Icc,volume_map_spaceScale hk,
    Measure.restrict_smul,boxMeasure]

namespace SectionFour

/-- Joint dilation of radius, terminal time, coupling and the underlying noise. -/
theorem ae_fullWindowAverage_parabolic (hN : SatisfiesMecke N P (intensity d α)) (hα : 1<α)
    (hα2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hk : 0<k) (hw : 0<w) (hwα : w^α=k^(d+2))
    (hβ : 0<β) (hr : 0<R) (ht : 0≤t) :
    ∀ᵐ ω ∂P, fullWindowAverage α (k^d/w*β) (k*R) (k^2*t) ((N.map (parabolicAtom d hk hw)) ω) =
      (w*k^(-(d:ℝ)/α))*fullWindowAverage α β R t (N ω) := by
  let N' := N.map (parabolicAtom d hk hw)
  let g := fun (ω : Ω) (y : Fin d → ℝ) => uStar α (k^d/w*β) (N' ω) (k^2*t,y)
  let f := fun (ω : Ω) (x : Fin d → ℝ) => uStar α β (N ω) (t,x)
  have hmg : Measurable (uncurry g) := (measurable_uStar _ _).comp
    ((measurable_const.prodMk measurable_snd).prodMk (N'.measurable.comp measurable_fst))
  have hmf : Measurable (uncurry f) := (measurable_uStar _ _).comp
    ((measurable_const.prodMk measurable_snd).prodMk (N.measurable.comp measurable_fst))
  have he : ∀ᵐ ω ∂P, ∀ᵐ x ∂boxMeasure d R, g ω (k • x)=f ω x := by
    apply (Measure.ae_ae_comm (p := fun ω x => g ω (k • x)=f ω x) (measurableSet_eq_fun (hmg.comp (measurable_fst.prodMk ((measurable_const_smul k).comp measurable_snd))) hmf)).mpr
    exact ae_of_all _ fun x => ae_uStar_parabolic hN hα hα2 hd hk hw hwα hβ.le ht x
  have changeVar (v : (Fin d → ℝ) → ℝ) (hv : Measurable v) :
      (∫ y, v y ∂boxMeasure d (k*R)) = k^d*(∫ x, v (k • x) ∂boxMeasure d R) := by
    have hh := integral_map (μ := boxMeasure d R) (measurable_const_smul k).aemeasurable hv.aestronglyMeasurable
    rw [boxMeasure_map_spaceScale _ _ hk,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)] at hh
    change (k^d)⁻¹*(∫ y, v y ∂boxMeasure d (k*R)) = _ at hh
    rw [← hh]; field_simp
  have mass : (boxMeasure d (k*R)).real univ = k^d*(boxMeasure d R).real univ := by
    simpa using changeVar (fun _ => 1) measurable_const
  filter_upwards [he] with ω hω
  have gω : Measurable (g ω) := hmg.of_uncurry_left
  have hval := changeVar (g ω) gω
  rw [integral_congr_ae hω] at hval
  dsimp only [fullWindowAverage]
  change _*((∫ y,g ω y ∂_) - _) = _*(_*((∫ x,f ω x ∂_)-_))
  rw [hval,mass,Real.mul_rpow hk.le hr.le]
  field_simp <;> ring

end SectionFour
end StablePAM
