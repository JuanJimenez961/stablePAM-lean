import StablePAM.Moments.KernelMoment

/-! Exponentially weighted convolution estimates for flat and point-source
initial conditions. Both estimates use the same constant. -/
open MeasureTheory ENNReal Set
namespace StablePAM
variable {d : ℕ} {p rate : ℝ}

noncomputable def heatMomentCost (d : ℕ) (p rate : ℝ) :=
  4 * ((1/rate) ^ (1 - (d:ℝ)*(p-1)/2) * Real.Gamma (1 - (d:ℝ)*(p-1)/2))

noncomputable def heatMomentEnvelope (l rate p : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (q : ℝ × (Fin d → ℝ)) :=
  ENNReal.ofReal (2 * Real.exp (rate*(q.1-l))) * g q ^ p

/-- The weighted convolution multiplies the point-source envelope by at most
a constant tending to zero as rate tends to infinity. -/
theorem kernel_heatMomentConvolution (hp : 1 < p) (hd : (d:ℝ)*(p-1)/2 < 1) (hrate : 0 < rate)
    (l : ℝ) (v : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ s in Ioo l q.1, ∫⁻ y, heat (q.1-s) q.2 y^p * heatMomentEnvelope l rate p (kprof heat l v) (s,y) ≤
      ENNReal.ofReal (heatMomentCost d p rate) * heatMomentEnvelope l rate p (kprof heat l v) q := by
  let θ := (d:ℝ)*(p-1)/2
  let B := fun s : ℝ => ENNReal.ofReal (2*Real.exp (rate*(s-l)))
  let V := fun s : ℝ => ENNReal.ofReal (((q.1-s)*(s-l)/(q.1-l))^(-θ))
  have hpos : 0 ≤ θ := by dsimp [θ]; positivity
  have hB : Measurable B := by unfold B; fun_prop
  have hV : Measurable V := by unfold V; fun_prop
  calc
    _ ≤ ∫⁻ s in Ioo l q.1, (B s * V s) * heat (q.1-l) q.2 v ^ p := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      have h := lintegral_heat_rpow_mul_heat_rpow_le (sub_nonneg.mpr hp.le) (sub_pos.mpr hs.2)
        (sub_pos.mpr hs.1) q.2 v
      rw [show 1+(p-1)=p by ring,show q.1-s+(s-l)=q.1-l by ring] at h
      change (∫⁻ y, heat (q.1-s) q.2 y ^ p * (B s * heat (s-l) y v ^ p)) ≤ _
      simp_rw [mul_left_comm _ (B s)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
      exact mul_le_mul' le_rfl h
    _ ≤ _ := by
      have hm : Measurable (fun s => B s * V s) := hB.mul hV
      rw [lintegral_mul_const _ hm]
      have h := lintegral_Ioo_bridge hpos hd hrate l q.1
      change (∫⁻ s in Ioo l q.1, B s * V s) ≤ ENNReal.ofReal
        ((2*Real.exp (rate*(q.1-l)))*heatMomentCost d p rate) at h
      rw [ENNReal.ofReal_mul (by positivity)] at h
      unfold heatMomentEnvelope kprof
      rw [← mul_assoc,mul_comm (ENNReal.ofReal (heatMomentCost d p rate))]
      exact mul_le_mul' h le_rfl

theorem flat_heatMomentConvolution (hp : 1 < p) (hd : (d:ℝ)*(p-1)/2 < 1) (hrate : 0 < rate)
    (q : ℝ × (Fin d → ℝ)) :
    ∫⁻ s in Ioo 0 q.1, ∫⁻ y, heat (q.1-s) q.2 y^p * heatMomentEnvelope 0 rate p (fun _ => 1) (s,y) ≤
      ENNReal.ofReal (heatMomentCost d p rate) * heatMomentEnvelope 0 rate p (fun _ => 1) q := by
  let θ := (d:ℝ)*(p-1)/2
  have h := lintegral_Ioo_rpow_mul_exp_le (ϑ := θ) hd hrate q.1
  unfold heatMomentEnvelope
  simp only [sub_zero,ENNReal.one_rpow,mul_one] at *
  apply le_trans _ (h.trans ?_)
  · apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' ?_ le_rfl
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal ((q.1-s)^(-θ)) * heat (q.1-s) q.2 y := by
        apply lintegral_mono
        intro y
        calc
          _ = heat (q.1-s) q.2 y ^ (p-1) * heat (q.1-s) q.2 y := by
            have e := ENNReal.rpow_add_of_nonneg (x := heat (q.1-s) q.2 y) (p-1) 1
              (sub_nonneg.mpr hp.le) zero_le_one
            simpa only [sub_add_cancel,ENNReal.rpow_one] using e
          _ ≤ _ := mul_le_mul' (heat_rpow_le (sub_nonneg.mpr hp.le) (sub_pos.mpr hs.2) q.2 y) le_rfl
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heat_lintegral_eq_one (sub_pos.mpr hs.2),mul_one]
  · rw [← ENNReal.ofReal_mul (by
      unfold heatMomentCost
      positivity [Real.Gamma_pos_of_pos (sub_pos.mpr hd)])]
    apply ENNReal.ofReal_le_ofReal
    dsimp [heatMomentCost,θ]
    have hΓ := (Real.Gamma_pos_of_pos (sub_pos.mpr hd)).le
    have hr : 0 ≤ (1/rate) ^ (1-(d:ℝ)*(p-1)/2) := Real.rpow_nonneg (by positivity) _
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.exp (rate*q.1)) (mul_nonneg hr hΓ)]

end StablePAM
