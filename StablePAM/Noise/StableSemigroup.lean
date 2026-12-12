import StablePAM.Noise.StableSmoothing

/-! Semigroup on Lipschitz functions obtained by averaging the constructed stable law. -/
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal MeasureTheory
namespace StablePAM
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

/-- Scaling law for independent stable increments, on one copy of the product space. -/
theorem map_add_scaled_pair_of_standardStableLaw (hμ : IsStandardStableLaw α μ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < α) (hab : a^α+b^α=c^α) :
    (μ.prod μ).map (fun z : ℝ × ℝ => a*z.1+b*z.2) = μ.map (c*·) := by
  let E := fun t : ℝ => -((|t|^α:ℝ):ℂ) + ((|t|^α*Real.sign t*Real.tan (Real.pi*α/2):ℝ):ℂ)*Complex.I
  have hP {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : charFun μ (r*t) = Complex.exp (((r^α:ℝ):ℂ)*E t) := by
    rw [hμ]
    rcases hr.eq_or_lt with rfl|h
    · simp [Real.zero_rpow hp.ne']
    · have hs : Real.sign (r*t) = Real.sign t := by
        rcases lt_trichotomy t 0 with ht|rfl|ht
        · rw [Real.sign_of_neg ht,Real.sign_of_neg (mul_neg_of_pos_of_neg h ht)]
        · simp
        · rw [Real.sign_of_pos ht,Real.sign_of_pos (mul_pos h ht)]
      rw [abs_mul,abs_of_pos h,Real.mul_rpow h.le (abs_nonneg _),hs]
      unfold E; push_cast; ring_nf
  have hm (r : ℝ) : Measurable (r*·) := measurable_const.mul measurable_id
  have hcv : (μ.map (a*·)) ∗ (μ.map (b*·)) = μ.map (c*·) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_conv,charFun_map_mul,charFun_map_mul,charFun_map_mul,hP ha,hP hb,hP hc,← Complex.exp_add,
      ← add_mul,← Complex.ofReal_add,hab]
  rw [← hcv,Measure.conv,Measure.map_prod_map μ μ (hm a) (hm b),Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Stable averaging composes by adding the α-th powers of the scales. -/
theorem stableSmooth_compose (hμ : IsStandardStableLaw α μ) (hp : 1 < α) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a^α+b^α=c^α) (x : ℝ) :
    stableSmooth μ (stableSmooth μ f b) a x = stableSmooth μ f c x := by
  have hmF : Continuous (fun v : ℝ => f (x+v)) := hf.continuous.comp (continuous_const.add continuous_id)
  let T := fun z : ℝ × ℝ => a*z.1+b*z.2
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hmap := map_add_scaled_pair_of_standardStableLaw hμ ha hb hc (zero_lt_one.trans hp) hab
  have hi : Integrable (fun v => f (x+v)) (μ.map (c*·)) := by
    apply (integrable_map_measure hmF.aestronglyMeasurable (measurable_const.mul measurable_id).aemeasurable).mpr
    exact stableSmooth_integrable hμ hp hf c x
  have hpair : Integrable (fun z : ℝ × ℝ => f (x+T z)) (μ.prod μ) := by
    rw [← hmap] at hi
    exact (integrable_map_measure hmF.aestronglyMeasurable hT.aemeasurable).mp hi
  calc
    _ = ∫ z : ℝ × ℝ, f (x+T z) ∂μ.prod μ := by
      rw [integral_prod _ hpair]
      simp [stableSmooth,T,add_assoc]
    _ = ∫ v, f (x+v) ∂μ.map (c*·) := by
      rw [← hmap,integral_map hT.aemeasurable hmF.aestronglyMeasurable]
    _ = _ := by
      rw [integral_map (by fun_prop : AEMeasurable (c*·) μ) hmF.aestronglyMeasurable]
      rfl

/-- Stable semigroup parametrized by the elapsed clock time and normalization. -/
noncomputable def stableSemigroup (μ : Measure ℝ) (α c : ℝ) (r : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  stableSmooth μ f ((c*r)^(1/α))

theorem stableSemigroup_add (hμ : IsStandardStableLaw α μ) (hp : 1 < α) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x : ℝ) :
    stableSemigroup μ α c a (stableSemigroup μ α c b f) x = stableSemigroup μ α c (a+b) f x := by
  have h (u : ℝ) (hu : 0 ≤ u) : ((c*u)^(1/α))^α = c*u := by
    rw [← Real.rpow_mul (mul_nonneg hc hu),one_div_mul_cancel (zero_lt_one.trans hp).ne',Real.rpow_one]
  apply stableSmooth_compose hμ hp hf (Real.rpow_nonneg (mul_nonneg hc ha) _) (Real.rpow_nonneg (mul_nonneg hc hb) _)
    (Real.rpow_nonneg (mul_nonneg hc (add_nonneg ha hb)) _)
  rw [h a ha,h b hb,h (a+b) (add_nonneg ha hb),mul_add]

end StablePAM
