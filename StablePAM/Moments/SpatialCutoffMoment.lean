import StablePAM.Moments.SpatialTruncation
import StablePAM.Moments.SpatialHeatMoment

/-! Uniform void-localized moments of the unbounded-mark cutoff solution. -/
open MeasureTheory ProbabilityTheory Real ENNReal Set
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β γ L r t : ℝ}

/-- Two exponents strictly above α, compatible with both Gaussian time integrability
and the spatial growth needed for a positive-probability localization. -/
theorem exists_spatial_moment_exponents (hα : 1 < α) (hα2 : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) :
    ∃ γ r r' : ℝ, 0 ≤ γ ∧ (d:ℝ) < γ*α ∧ α < r ∧ r < r' ∧ r' < 2 ∧
      γ*(r-α) < 1-(d:ℝ)*(r-1)/2 ∧ γ*(r'-α) < 1-(d:ℝ)*(r'-1)/2 := by
  let γ := ((d:ℝ)+1)/α
  let D := 1+γ+(d:ℝ)/2
  have hα0 := zero_lt_one.trans hα
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hgap : 0 < (1-(d:ℝ)*(α-1)/2)/D := div_pos (sub_pos.mpr hd) hD
  obtain ⟨e,he,he'⟩ := exists_between (lt_min (sub_pos.mpr hα2) hgap)
  have hedge := (lt_div_iff₀ hD).mp (he'.trans_le (min_le_right _ _))
  dsimp [D] at hedge
  refine ⟨γ,α+e/2,α+e,hγ.le,?_,by linarith,by linarith,by linarith [he'.trans_le (min_le_left _ _)],?_,?_⟩
  · dsimp [γ]; field_simp; linarith
  · nlinarith [mul_nonneg hγ.le he.le,mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) he.le]
  · nlinarith

/-- For every admissible order r, the localized moment has a finite deterministic
envelope independent of a, integrable against the terminal heat kernel to power r. -/
theorem exists_void_cutoffSolTop_moment (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hr : α < r) (hr2 : r < 2) (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    (hgap : γ*(r-α) < 1-(d:ℝ)*(r-1)/2) (t : ℝ) (x : Fin d → ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ {a : ℝ}, 0 < a → ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ t →
        ∫⁻ ω, voidInd (truncSet t x γ L) (N ω) * cutoffSolTop α β a (N ω) q ^ r ∂P ≤
          spatialEnvelope x A q) ∧
      (∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y ^ r * spatialEnvelope x A (s,y)) < ∞ := by
  have hk : 0 ≤ spatialMarkConst α β r L := by
    dsimp [spatialMarkConst]; positivity [zero_lt_one.trans hα,sub_pos.mpr hr]
  obtain ⟨A,hA,hstep,hfin⟩ := exists_spatial_envelope (T := t) (mul_nonneg hγ (sub_nonneg.mpr hr.le))
    (hα.trans hr).le hgap hk x
  refine ⟨A,hA,?_,hfin⟩
  intro a ha q hq ht
  apply (lintegral_void_cutoffSolTop_le_picard hN x hα hβ ha hr hr2 hL q hq ht).trans
  apply iSup_le; intro K
  induction K generalizing q with
  | zero => exact zero_le
  | succ K ih =>
    rw [BK_succ,sol_zero,show 1+(r-1)=r by ring,ENNReal.one_rpow]
    simp only [solK_zero]
    apply le_trans _ (hstep q hq ht)
    apply add_le_add le_rfl
    apply mul_le_mul' le_rfl
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    have hm : Measurable fun y => heat (q.1-s) q.2 y ^ r * spatialEnvelope x A (s,y) := by
      apply Measurable.mul
      · exact (measurable_heat.comp (by fun_prop : Measurable (fun y : Fin d → ℝ => (q.1-s,q.2,y)))).pow_const r
      · unfold spatialEnvelope; fun_prop
    calc
      _ ≤ ∫⁻ y, heat (q.1-s) q.2 y ^ r * spatialEnvelope x A (s,y) ∂spatialLaw x (γ*(r-α)) :=
        lintegral_mono fun y => mul_le_mul' le_rfl (ih (s,y) hs.1.le (hs.2.le.trans ht))
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm

/-- A common localization exponent and a common envelope for two moment orders.
The orders and γ are chosen before the terminal point and truncation level. -/
theorem exists_two_void_moments (hN : SatisfiesMecke N P (intensity d α))
    (hα : 1 < α) (hα2 : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) :
    ∃ γ p p' : ℝ, (d:ℝ) < γ*α ∧ α < p ∧ p < p' ∧ p' < 2 ∧ (d:ℝ)*(p'-1)/2 < 1 ∧
      ∀ (t : ℝ) (x : Fin d → ℝ) (L : ℝ), 0 ≤ L → ∃ A : ℝ, 1 ≤ A ∧
        ∀ r ∈ ({p,p'} : Set ℝ),
          (∀ {a : ℝ}, 0 < a → ∀ q : ℝ × (Fin d → ℝ), 0 ≤ q.1 → q.1 ≤ t →
            ∫⁻ ω, voidInd (truncSet t x γ L) (N ω) * cutoffSolTop α β a (N ω) q^r ∂P ≤
              spatialEnvelope x A q) ∧
          (∫⁻ s in Ioo 0 t, ∫⁻ y, heat (t-s) x y^r * spatialEnvelope x A (s,y)) < ∞ := by
  obtain ⟨γ,p,p',hγ,hγα,hp,hpp,hp2,hg,hg'⟩ := exists_spatial_moment_exponents hα hα2 hd
  have hd' : (d:ℝ)*(p'-1)/2 < 1 := by linarith [mul_nonneg hγ (sub_nonneg.mpr (hp.trans hpp).le)]
  refine ⟨γ,p,p',hγα,hp,hpp,hp2,hd',?_⟩
  intro t x L hL
  obtain ⟨A,hA,h₁,_⟩ := exists_void_cutoffSolTop_moment hN hα hβ hp (hpp.trans hp2) hγ hL hg t x
  obtain ⟨A',_,h₂,_⟩ := exists_void_cutoffSolTop_moment hN hα hβ (hp.trans hpp) hp2 hγ hL hg' t x
  have ha := hA.trans (le_max_left A A')
  have mono {b : ℝ} (hb : b ≤ max A A') (q : ℝ × (Fin d → ℝ)) (hs : 0 ≤ q.1) :
      spatialEnvelope x b q ≤ spatialEnvelope x (max A A') q := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs)
  refine ⟨_,ha,?_⟩
  intro r hr
  rcases hr with h | h
  · subst r
    exact ⟨fun ha' q hs ht => (h₁ ha' q hs ht).trans (mono (le_max_left _ _) q hs),
      spatialEnvelope_integral_lt_top (hα.trans hp).le (by linarith [mul_nonneg hγ (sub_nonneg.mpr hp.le)])
        (zero_lt_one.trans_le ha) x⟩
  · change r = p' at h
    subst r
    exact ⟨fun ha' q hs ht => (h₂ ha' q hs ht).trans (mono (le_max_right _ _) q hs),
      spatialEnvelope_integral_lt_top (hα.trans (hp.trans hpp)).le hd' (zero_lt_one.trans_le ha) x⟩

end StablePAM
