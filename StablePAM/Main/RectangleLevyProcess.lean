import StablePAM.Noise.StableNoiseProcess
import StablePAM.Noise.SharpNoiseCadlag
import StablePAM.Main.RectangleFiniteDimensional

/-! The centered càdlàg Lévy process on a box and its actual jump exponent.
The process is built on the same Poisson noise used for the fluctuation limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace StablePAM.SectionFour
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

theorem rectangle_increment_levy_exponent (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (l u : Fin d → ℝ) (hl : l≤u) {s t : ℝ} (hs : 0≤s) (hst : s≤t) {X Y : Ω → ℝ}
    (hX : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) X)
    (hY : IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 s) Y) (v : ℝ) :
    charFun (P.map (fun ω => X ω-Y ω)) v =
      Complex.exp (((t-s:ℝ):ℂ)* ∫ z, scaledCompensatedWave v z ∂(ENNReal.ofReal (rectangleVolume l u) • levyMeasure α)) := by
  let g := boxIncrementAmplitude l u α s t
  have m := fun p (hp : 0<p) => boxIncrementAmplitude_moment (α := α) l u hl hs hst hp
  have hi := rectangle_increment_integral l u hN ha hl hs hst hX hY
  have h0 : ∀ q,0≤g q := by dsimp only [g]; rw [boxIncrementAmplitude_indicator l u hst]; exact indicator_nonneg (fun _ _ => zero_le_one)
  have H := charFun_detMarkIntegral hN ha ha2 (measurable_boxIncrementAmplitude l u) h0
    (by simpa only [Real.rpow_one] using (m 1 zero_lt_one).1) (m _ (zero_lt_one.trans ha)).1 hi.measurable hi.inMeasure v
  have he : (∫ z, scaledCompensatedWave v z ∂levyMeasure α) = (stableNormalization α : ℂ)*standardStableExponent α v :=
    (integral_stable_jump_char ha ha2 v).trans (normalized_standardStableExponent ha ha2 v).symm
  rw [H,(m _ (zero_lt_one.trans ha)).2,integral_smul_measure,ENNReal.toReal_ofReal (rectangleVolume_nonneg l u hl),Complex.real_smul,he,Complex.ofReal_mul]
  congr 1
  ring

/-- On the original model one can take càdlàg paths for every box. The coordinates
are centered, have independent stationary increments, and have the stated Lévy measure. -/
theorem exists_rectangle_levy_process (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (l u : Fin d → ℝ) (hl : l≤u) :
    ∃ Z : ℝ → Ω → ℝ, (∀ t,Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t => Z t ω) ∧
      (∀ t : ℝ≥0, IsDetStableIntegral N P α (rectangleSharpAmplitude l u α 1 t) (Z t)) ∧
      Z 0 =ᵐ[P] (fun _ => 0) ∧ (∀ t : ℝ≥0, (∫ ω,Z t ω ∂P)=0) ∧
      HasIndepIncrements (fun t : ℝ≥0 => Z t) P ∧
      (∀ s t : ℝ≥0, s≤t → ∀ v : ℝ, charFun (P.map (fun ω => Z t ω-Z s ω)) v =
        Complex.exp ((((t:ℝ)-s:ℝ):ℂ)* ∫ z, scaledCompensatedWave v z ∂(ENNReal.ofReal (rectangleVolume l u) • levyMeasure α))) ∧
      ∀ s : ℝ≥0, Tendsto (fun t : ℝ≥0 => ∫ ω, |Z t ω-Z s ω| ∂P) (𝓝 s) (𝓝 0) := by
  obtain ⟨Z,hm,hc,hI⟩ := exists_cadlag_rectangleSharp_process hN l u hl ha ha2
  have H := fun t : ℝ≥0 => hI t t.property
  refine ⟨Z,hm,hc,H,rectangleSharpIntegral_zero l u (hI 0 le_rfl),?_,
    rectangle_stable_independent_increments l u hN ha hl H,?_,
    rectangle_stable_continuous_in_mean l u hN ha ha2 hl H⟩
  · intro t
    apply (H t).mean_zero hN ha (measurable_rectangleSharpAmplitude l u)
    have h := integrable_rectangleSharp_rpow (α := α) (R := (1:ℝ)) (p := (1:ℝ)) l u hl zero_lt_one t.property zero_lt_one
    simp only [Real.rpow_one] at h
    exact h
  · exact fun s t hst v => rectangle_increment_levy_exponent hN ha ha2 l u hl s.property hst (H t) (H s) v

end StablePAM.SectionFour
