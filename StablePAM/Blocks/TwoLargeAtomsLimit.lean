import StablePAM.Blocks.TwoLargeAtoms
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A single almost-sure event gives the full two-atom lower bound for every
ordered atom pair, with the manuscript's liminf coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace StablePAM
attribute [local irreducible] cutoffSolTop pairCutoffCoefficient
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β t : ℝ}

/-- For any deterministic descending cutoff sequence tending to zero, the liminf
of spatial masses equals the full mass on one event for a given finite window. -/
theorem ae_spatialMass_liminf (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α) (ha2 : α<2)
    (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t) (B : Measure (Fin d → ℝ)) [IsFiniteMeasure B]
    {a : ℕ → ℝ} (hpos : ∀ k,0<a k) (hanti : ∀ k,a (k+1) ≤ a k) (hlim : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (uStar α β (N ω) (t,x)) ∂B) =
      liminf (fun k => ∫⁻ x, cutoffSolTop α β (a k) (N ω) (t,x) ∂B) atTop := by
  let F := fun (z : (Fin d → ℝ) × Ω) => ENNReal.ofReal (uStar α β (N z.2) (t,z.1))
  let U := fun k (z : (Fin d → ℝ) × Ω) => cutoffSolTop α β (a k) (N z.2) (t,z.1)
  have mF : Measurable F := ((measurable_uStar α β).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))).ennreal_ofReal
  have mU (k : ℕ) : Measurable (U k) := by
    let e : (Fin d → ℝ) × Ω → (ℝ × (Fin d → ℝ)) × Ω := fun z => ((t,z.1),z.2)
    have he : Measurable e := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact (measurable_cutoffSolTop (N := N) (α := α) (β := β) (a := a k)).comp he
  have hpt (x : Fin d → ℝ) : ∀ᵐ ω ∂P, F (x,ω) ≤ liminf (fun k => U k (x,ω)) atTop := by
    filter_upwards [ae_tendsto_seqLimit (q := (t,x)) hN ha hβ hpos hanti ht,
      seqLimit_ae_eq_solLimit (q := (t,x)) hN ha ha2 hd hβ hpos hanti hlim ht,
      ae_uStar_eq (q := (t,x)) hN ha hβ ht] with ω h₁ h₂ h₃
    calc
      F (x,ω) = liminf (fun k => ENNReal.ofReal (seqSolReal N α β a (t,x) k ω)) atTop := by
        dsimp only [F]; rw [h₃,←h₂]; exact ((ENNReal.continuous_ofReal.tendsto _).comp h₁).liminf_eq.symm
      _ ≤ _ := Filter.liminf_le_liminf (.of_forall fun _ => ENNReal.ofReal_toReal_le)
  have hf : ∀ᵐ ω ∂P, ∀ᵐ x ∂B, F (x,ω) ≤ liminf (fun k => U k (x,ω)) atTop :=
    (Measure.ae_ae_comm (μ := B) (ν := P) (p := fun x ω => F (x,ω) ≤ liminf (fun k => U k (x,ω)) atTop)
      (measurableSet_le mF (Measurable.liminf mU))).mp (ae_of_all _ hpt)
  have lower := hf.mono (fun ω e => (lintegral_mono_ae e).trans (lintegral_liminf_le (fun k => (mU k).comp (measurable_id.prodMk measurable_const))))
  have eqF : (∫⁻ ω, ∫⁻ x, F (x,ω) ∂B ∂P) = B univ := by
    rw [lintegral_lintegral_swap (f := fun ω x => F (x,ω)) (mF.comp measurable_swap).aemeasurable]
    simp only [F,lintegral_uStar_eq hN ha ha2 hd hβ t _ ht,lintegral_const,one_mul]
  have eqU (k) : (∫⁻ ω, ∫⁻ x, U k (x,ω) ∂B ∂P) = B univ := by
    rw [lintegral_lintegral_swap (f := fun ω x => U k (x,ω)) ((mU k).comp measurable_swap).aemeasurable]
    simp only [U,lintegral_cutoffSolTop hN ha hβ (hpos k) ht,lintegral_const,one_mul]
  have mm (k : ℕ) : Measurable (fun ω => ∫⁻ x, U k (x,ω) ∂B) :=
    ((mU k).comp measurable_swap).lintegral_prod_right'
  apply ae_eq_of_ae_le_of_lintegral_le lower (eqF.trans_ne (measure_ne_top _ _)) (Measurable.liminf mm).aemeasurable
  exact (lintegral_liminf_le mm).trans (by simp only [eqU,liminf_const,eqF,le_refl])

noncomputable def pairLimitCoefficient (α β t : ℝ) (a : ℕ → ℝ) (B : Measure (Fin d → ℝ))
    (n : Measure (Atom (Fin d → ℝ))) (p v : Atom (Fin d → ℝ)) : ℝ :=
  (liminf (fun k => pairCutoffCoefficient α β (a k) t B n p v) atTop).toReal

/-- The full field's spatial mass dominates every two-large-atom contribution on the
same event. The observation measure can be any finite measure, including a bounded Borel set. -/
theorem ae_fullSpatialMass_two_large_atoms (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0≤β) (ht : 0≤t)
    (B : Measure (Fin d → ℝ)) [IsFiniteMeasure B] {a : ℕ → ℝ} (hpos : ∀ k,0<a k)
    (ha1 : ∀ k,a k≤1) (hanti : ∀ k,a (k+1) ≤ a k) (hlim : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ p v : Atom (Fin d → ℝ), 1 ≤ N ω {p} → 1 ≤ N ω {v} → 1 < p.2.2 → 1 < v.2.2 →
      0 < p.1 → p.1 < v.1 → v.1 < t →
      β^2*p.2.2*v.2.2 * pairLimitCoefficient α β t a B (N ω) p v ≤ ∫ x, uStar α β (N ω) (t,x) ∂B := by
  let F := fun (z : (Fin d → ℝ) × Ω) => ENNReal.ofReal (uStar α β (N z.2) (t,z.1))
  have mF : Measurable F := ((measurable_uStar α β).comp ((measurable_const.prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))).ennreal_ofReal
  have hmass : (∫⁻ ω, ∫⁻ x, F (x,ω) ∂B ∂P) = B univ := by
    rw [lintegral_lintegral_swap (f := fun ω x => F (x,ω)) (mF.comp measurable_swap).aemeasurable]
    simp only [F,lintegral_uStar_eq hN ha ha2 hd hβ t _ ht,lintegral_const,one_mul]
  filter_upwards [ae_spatialMass_liminf hN ha ha2 hd hβ ht B hpos hanti hlim,
    ae_lt_top ((mF.comp measurable_swap).lintegral_prod_right') (hmass.trans_ne (measure_ne_top _ _))] with ω hmass' hfin
  intro p v hp hv hpz hvz h₀ h₁ h₂
  let w := weightAll β p.2.2*weightAll β v.2.2
  let C := fun k => pairCutoffCoefficient α β (a k) t B (N ω) p v
  have H (k) := cutoffSpatialMass_two_large_atoms α β (ha1 k) B (N ω) hp hv hpz hvz h₀ h₁ h₂
  have hmul : w * liminf C atTop ≤ ∫⁻ x, F (x,ω) ∂B := by
    calc
      w*liminf C atTop = liminf (fun _ : ℕ => w) atTop * liminf C atTop := by rw [liminf_const]
      _ ≤ liminf (fun k => w*C k) atTop := ENNReal.le_liminf_mul
      _ ≤ _ := (Filter.liminf_le_liminf (Eventually.of_forall H)).trans_eq hmass'.symm
  have hreal := ENNReal.toReal_mono hfin.ne hmul
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => uStar_nonneg α β (N ω) (t,x)))
    ((measurable_uStar α β).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable]
  simp only [w,weightAll,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hβ (zero_lt_one.trans hpz).le),
    ENNReal.toReal_ofReal (mul_nonneg hβ (zero_lt_one.trans hvz).le)] at hreal
  exact (le_of_eq (by dsimp only [pairLimitCoefficient,C]; ring)).trans hreal

end StablePAM
