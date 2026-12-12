import StablePAM.Windows.ParabolicDilation
import StablePAM.Noise.WindowStableIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Spatial dilation preserves the joint law of deterministic stable integrals.
All coordinates use the same compensated Poisson noise, including for overlapping supports. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace StablePAM

noncomputable def spatialNoiseEquiv (d : ℕ) {k w : ℝ} (hk : 0<k) (hw : 0<w) :
    Atom (Fin d → ℝ) ≃ᵐ Atom (Fin d → ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodCongr (MeasurableEquiv.smul₀ k hk.ne') (MeasurableEquiv.smul₀ w hw.ne'))

theorem intensity_map_spatialNoise {d : ℕ} {α k w : ℝ} (hα : 0≤α) (hk : 0<k) (hw : 0<w)
    (hwα : w^α = k^d) : (intensity d α).map (spatialNoiseEquiv d hk hw) = intensity d α := by
  change (((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))).map
    (Prod.map id (Prod.map (k • ·) (w*·)))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_id,volume_map_spaceScale hk,map_mul_levyMeasure hα hw,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.prod_smul_right,Measure.prod_smul_right,smul_smul,hwα,← ENNReal.ofReal_mul (by positivity : 0≤(k^d)⁻¹),inv_mul_cancel₀ (pow_ne_zero _ hk.ne'),
    ENNReal.ofReal_one,one_smul]
  rfl

noncomputable def scaledNoiseAmplitude {d : ℕ} (k w : ℝ) (g : SpaceTime d → ℝ) (q : SpaceTime d) : ℝ :=
  w * g (q.1,k • q.2)

theorem detMarkIntegral_spatialNoise {d : ℕ} {α k w : ℝ} (hα : 0≤α) (hk : 0<k) (hw : 0<w)
    (hwα : w^α = k^d) (a : ℝ) (g : SpaceTime d → ℝ) (m : Measure (Atom (Fin d → ℝ))) :
    detMarkIntegral α g (Ioi (w*a)) (m.map (spatialNoiseEquiv d hk hw)) =
    detMarkIntegral α (scaledNoiseAmplitude k w g) (Ioi a) m := by
  let e := spatialNoiseEquiv d hk hw
  have he (p : Atom (Fin d → ℝ)) : markAmplitude g (Ioi (w*a)) (e p) =
      markAmplitude (scaledNoiseAmplitude k w g) (Ioi a) p := by
    change g (p.1,k • p.2.1) * (Ioi (w*a)).indicator id (w*p.2.2) = w*g (p.1,k • p.2.1)*(Ioi a).indicator id p.2.2
    by_cases h : a < p.2.2
    · rw [indicator_of_mem (mul_lt_mul_of_pos_left h hw : w*p.2.2 ∈ Ioi (w*a)),indicator_of_mem h]; simp only [id_eq]; ring
    · rw [indicator_of_notMem (fun h' => h ((mul_lt_mul_iff_right₀ hw).mp h')),indicator_of_notMem h,mul_zero,mul_zero]
  have hp : MeasurePreserving e (intensity d α) (intensity d α) := ⟨e.measurable,intensity_map_spatialNoise hα hk hw hwα⟩
  unfold detMarkIntegral compInt
  rw [show spatialNoiseEquiv d hk hw = e from rfl,e.measurableEmbedding.integral_map,
    ← hp.integral_comp e.measurableEmbedding (markAmplitude g (Ioi (w*a)))]
  simp only [he]

/-- Coordinatewise convergence in probability implies convergence of the finite random vector. -/
theorem tendstoInMeasure_finite_vector {J I Ω : Type*} [Fintype J] [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter I} {X : I → Ω → J → ℝ} {Y : Ω → J → ℝ}
    (h : ∀ j, TendstoInMeasure P (fun i ω => X i ω j) l (fun ω => Y ω j)) :
    TendstoInMeasure P X l Y := by
  intro ε hε
  have hsum := tendsto_finsetSum (Finset.univ : Finset J) (fun j _ => h j ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsum)
    (fun _ => zero_le) (fun i => ?_)
  refine (measure_mono (t := ⋃ j, {ω | ε ≤ edist (X i ω j) (Y ω j)}) ?_).trans (measure_iUnion_fintype_le P _)
  intro ω hω
  by_contra hn
  simp only [mem_iUnion,mem_ofPred_eq,not_exists,not_le] at hn
  change ε ≤ edist (X i ω) (Y ω) at hω
  exact (not_lt_of_ge hω) (by rw [edist_pi_def,Finset.sup_lt_iff hε]; exact fun j _ => hn j)


variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α k w : ℝ}

set_option maxHeartbeats 350000 in
/-- A single spatial change of variables gives equality of joint laws, for every finite
family of nonnegative amplitudes and for any measurable versions of their cutoff limits. -/
theorem joint_detStableIntegral_spatial_law {J : Type*} [Fintype J]
    (hN : SatisfiesMecke N P (intensity d α)) (hα : 0 ≤ α) (hk : 0<k) (hw : 0<w)
    (hwα : w^α = k^d) {g : J → SpaceTime d → ℝ} (hg : ∀ j, Measurable (g j))
    (hg0 : ∀ j q, 0 ≤ g j q) {X Y : Ω → J → ℝ}
    (hX : ∀ j, IsDetStableIntegral N P α (scaledNoiseAmplitude k w (g j)) (fun ω => X ω j))
    (hY : ∀ j, IsDetStableIntegral N P α (g j) (fun ω => Y ω j)) : P.map X = P.map Y := by
  let e := spatialNoiseEquiv d hk hw
  let F := fun a (m : Measure (Atom (Fin d → ℝ))) j => detMarkIntegral α (g j) (Ioi (w*a)) m
  let U := fun a ω j => detMarkIntegral α (scaledNoiseAmplitude k w (g j)) (Ioi a) (N ω)
  let V := fun a ω => F a (N ω)
  have he : SatisfiesMecke (N.map e) P (intensity d α) := by
    simpa only [e,intensity_map_spatialNoise hα hk hw hwα] using satisfiesMecke_map hN e
  have hscale : Tendsto (fun a : ℝ => w*a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul w
    · filter_upwards [self_mem_nhdsWithin] with a ha using mul_pos hw ha
  have hsg (j : J) : Measurable (scaledNoiseAmplitude k w (g j)) := by
    unfold scaledNoiseAmplitude
    exact measurable_const.mul ((hg j).comp (measurable_fst.prodMk ((continuous_const_smul k).measurable.comp measurable_snd)))
  have hU (a : ℝ) : Measurable (U a) := by
    apply Measurable.of_eval
    intro j
    exact measurable_detMarkIntegral (N := N) (α := α) (I := Ioi a) (hsg j) measurableSet_Ioi
  have hV (a : ℝ) : Measurable (V a) := by
    apply Measurable.of_eval
    intro j
    exact measurable_detMarkIntegral (N := N) (α := α) (I := Ioi (w*a)) (hg j) measurableSet_Ioi
  have ux := (tendstoInMeasure_finite_vector (X := U) (Y := X) (fun j => (hX j).inMeasure)).tendstoInDistribution_of_aemeasurable
    (fun a => (hU a).aemeasurable) ((Measurable.of_eval (fun j => (hX j).measurable)).aemeasurable)
  have vy := (tendstoInMeasure_finite_vector (X := V) (Y := Y) (fun j ε hε => ((hY j).inMeasure ε hε).comp hscale)).tendstoInDistribution_of_aemeasurable
    (fun a => (hV a).aemeasurable) ((Measurable.of_eval (fun j => (hY j).measurable)).aemeasurable)
  apply tendstoInDistribution_unique U ux
  refine ⟨fun a => (hU a).aemeasurable,vy.aemeasurable_limit,vy.tendsto.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply Subtype.ext
  have hFm : Measurable (F a) := Measurable.of_eval fun j =>
    (measurable_integral_nonnegative (measurable_markAmplitude (hg j) measurableSet_Ioi)
      (markAmplitude_nonneg (hg0 j) (Ioi_subset_Ioi (mul_pos hw ha).le))).sub measurable_const
  have ht := map_comp_eq_of_satisfiesMecke he hN hFm
  have hmap (ω : Ω) : F a ((N.map e) ω) = U a ω := by
    funext j
    rw [Kernel.map_apply _ e.measurable]
    exact detMarkIntegral_spatialNoise hα hk hw hwα a (g j) (N ω)
  simpa only [hmap] using ht.symm

end StablePAM
