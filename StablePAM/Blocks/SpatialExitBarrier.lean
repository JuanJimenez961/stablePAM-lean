import StablePAM.Solution.Model

/-! Exponential space-time harmonic barriers for the heat kernel on a cube. -/
open MeasureTheory ProbabilityTheory ENNReal Set Real
namespace StablePAM
variable {d : ℕ}

noncomputable def coordinateBarrier (i : Fin d) (z : Fin d → ℝ) (a b : ℝ)
    (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (a*(q.2 i-z i)+a^2*q.1/2-b))

private theorem heat1_tilt {u : ℝ} (hu : 0<u) (x y z a b s : ℝ) :
    heat1 u (x-y)*exp (a*(y-z)+a^2*s/2-b) =
    heat1 u ((x+a*u)-y)*exp (a*(x-z)+a^2*(s+u)/2-b) := by
  unfold heat1
  simp only [mul_assoc,← exp_add]
  congr 2; field_simp; ring

set_option maxHeartbeats 900000 in
theorem coordinateBarrier_harmonic (i : Fin d) (z : Fin d → ℝ) (a b : ℝ) :
    IsHarmonic heat volume 0 (coordinateBarrier i z a b) := by
  refine ⟨by unfold coordinateBarrier; fun_prop,?_⟩
  intro s r x _ hsr
  let u := r-s
  have hu : 0<u := sub_pos.mpr hsr
  let v := Function.update x i (x i+a*u)
  have htilt (y : Fin d → ℝ) : heat u x y*coordinateBarrier i z a b (s,y) =
      heat u v y*coordinateBarrier i z a b (r,x) := by
    unfold heat coordinateBarrier
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => heat1_nonneg u (x j-y j))),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => heat1_nonneg u (v j-y j)))]
    apply congrArg ENNReal.ofReal
    rw [← Finset.prod_erase_mul Finset.univ (fun j => heat1 u (x j-y j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => heat1 u (v j-y j)) (Finset.mem_univ i)]
    have e : (∏ j ∈ Finset.univ.erase i, heat1 u (v j-y j)) = ∏ j ∈ Finset.univ.erase i, heat1 u (x j-y j) := by
      apply Finset.prod_congr rfl; intro j hj
      rw [show v j=x j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
    rw [e,mul_assoc,mul_assoc,show v i=x i+a*u from Function.update_self ..,heat1_tilt hu]
    dsimp only [u]; rw [add_sub_cancel]
  change (∫⁻ y, heat u x y*coordinateBarrier i z a b (s,y))=_
  simp_rw [htilt]
  rw [lintegral_mul_const' _ _ (show coordinateBarrier i z a b (r,x) ≠ ∞ from ENNReal.ofReal_ne_top),isTransitionDensity_heat.lintegral_eq_one _ _ hu,one_mul]

noncomputable def spatialExitBarrier (z : Fin d → ℝ) (a L : ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ∑ i, (coordinateBarrier i z a (a*L) q + coordinateBarrier i z (-a) (a*L) q)

private theorem isHarmonic_add {f g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
    (hf : IsHarmonic heat volume 0 f) (hg : IsHarmonic heat volume 0 g) :
    IsHarmonic heat volume 0 (fun q => f q+g q) := by
  refine ⟨hf.measurable.add hg.measurable,?_⟩
  intro s r x hs hr
  have hh : Measurable (fun y : Fin d → ℝ => (r-s,x,y)) := by fun_prop
  have hρ := (measurable_heat (d := d)).comp hh
  change Measurable (fun y : Fin d → ℝ => heat (r-s) x y) at hρ
  have hF : Measurable (fun y => heat (r-s) x y*f (s,y)) :=
    hρ.mul (hf.measurable.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ y, heat (r-s) x y*(f (s,y)+g (s,y)))=f (r,x)+g (r,x)
  simp only [mul_add]
  rw [lintegral_add_left hF,hf.lintegral_eq s r x hs hr,hg.lintegral_eq s r x hs hr]

private theorem isHarmonic_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (hf : ∀ i, IsHarmonic heat volume 0 (f i)) :
    IsHarmonic heat volume 0 (fun q => ∑ i ∈ S, f i q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp [measurable_const],by simp⟩
  | insert a S ha ih =>
    simpa only [Finset.sum_insert ha] using (isHarmonic_add (hf a) ih)

theorem spatialExitBarrier_harmonic (z : Fin d → ℝ) (a L : ℝ) :
    IsHarmonic heat volume 0 (spatialExitBarrier z a L) :=
  isHarmonic_sum Finset.univ _ (fun i => isHarmonic_add
    (coordinateBarrier_harmonic i z a (a*L)) (coordinateBarrier_harmonic i z (-a) (a*L)))

theorem one_le_spatialExitBarrier (z y : Fin d → ℝ) {a L s : ℝ} (ha : 0≤a) (hs : 0≤s)
    (h : ¬ ∀ i, |y i-z i|<L) : 1≤spatialExitBarrier z a L (s,y) := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply le_trans _ (Finset.single_le_sum (f := fun i => coordinateBarrier i z a (a*L) (s,y)+coordinateBarrier i z (-a) (a*L) (s,y)) (fun _ _ => zero_le) (Finset.mem_univ i))
  rcases le_total 0 (y i-z i) with h|h
  · rw [abs_of_nonneg h] at hi
    apply le_trans _ (le_add_of_nonneg_right zero_le)
    unfold coordinateBarrier; rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal; apply one_le_exp
    dsimp only; nlinarith only [mul_le_mul_of_nonneg_left hi ha,mul_nonneg (sq_nonneg a) hs]
  · rw [abs_of_nonpos h] at hi
    apply le_trans _ (le_add_of_nonneg_left zero_le)
    unfold coordinateBarrier; rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal; apply one_le_exp
    dsimp only; nlinarith only [mul_le_mul_of_nonneg_left hi ha,mul_nonneg (sq_nonneg a) hs]

theorem spatialExitBarrier_at_center (x : Fin d → ℝ) {L t : ℝ} (ht : 0<t) :
    spatialExitBarrier x (L/t) L (t,x) = ENNReal.ofReal (2*(d:ℝ)*exp (-(L^2)/(2*t))) := by
  have h : (L/t)^2*t/2-(L/t)*L = -(L^2)/(2*t) := by field_simp; ring
  simp only [spatialExitBarrier,coordinateBarrier,sub_self,mul_zero,zero_add,neg_sq,h,
    ← ENNReal.ofReal_add (le_of_lt (exp_pos _)) (le_of_lt (exp_pos _)),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

end StablePAM
