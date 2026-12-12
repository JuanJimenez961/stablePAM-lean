import StablePAM.LargeMarks.LargeMarkRecursion
/-! Pathwise propagation across a time slice of zero configuration mass. -/
open MeasureTheory ProbabilityTheory ENNReal Set
namespace StablePAM
variable {X : Type*} [MeasurableSpace X] (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
  (l : ℝ) (g : ℝ × X → ℝ≥0∞) (m : Measure (Atom X)) [SFinite m]
  {lam : Measure X} [SFinite lam]

/-- A deterministic s-finite configuration gives zero mass to the slice at
Lebesgue-almost every time. -/
theorem ae_time_slice (m : Measure (Atom X)) [SFinite m] :
    ∀ᵐ s : ℝ, ∀ᵐ z ∂m, z.1 ≠ s := by
  apply (Measure.ae_ae_comm (μ := m) (ν := (volume : Measure ℝ))
    (p := fun (z : Atom X) (s : ℝ) => z.1 ≠ s)
    ((measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_snd).compl)).mp
  apply ae_of_all
  intro z
  exact (Measure.ae_ne (volume : Measure ℝ) z.1).mono fun _ h => Ne.symm h

theorem sol_propagation_at_null_slice (hρ : IsTransitionDensity ρ lam) (hw : Measurable w)
    (hg : IsHarmonic ρ lam l g) {s : ℝ} (hls : l < s) (hnull : ∀ᵐ z ∂m, z.1 ≠ s)
    (c : ℝ) (q : ℝ × X) (hsq : s < q.1) :
    (∫⁻ y, solK ρ w c m (s,y) q * sol ρ w l g c m (s,y) ∂lam) = sol ρ w l g c m q := by
  let F := fun j => chain ρ w l g m j
  let Z := fun i y => chain ρ w s (kprof ρ s y) m i
  let B := fun (i j : ℕ) (v : ℝ × X) => ∫⁻ y, Z i y v * F j (s,y) ∂lam
  have hF (j) : Measurable (F j) := measurable_chain ρ w l g hρ.measurable hw hg.measurable m j
  have hZ (i) : Measurable fun v : X × (ℝ × X) => Z i v.1 v.2 := by
    exact (measurable_chainK_kernel ρ w hρ.measurable hw (Kernel.const Unit m) i).comp
      (by fun_prop : Measurable fun v : X × (ℝ × X) => (((s,v.1),v.2),()))
  have hB (i j) : Measurable (B i j) :=
    ((hZ i).mul ((hF j).comp (by fun_prop : Measurable fun v : X × (ℝ × X) => (s,v.1)))).lintegral_prod_left'
  have eS (i j : ℕ) (v : ℝ × X) : B (i+1) j v = ∫⁻ z, link ρ w s v z * B i j (z.1,z.2.1) ∂m := by
    have hL : Measurable (link ρ w s v) := (measurable_link ρ w s hρ.measurable hw).comp
      (measurable_const.prodMk measurable_id)
    have hJ : Measurable fun u : X × Atom X => link ρ w s v u.2 *
        (Z i u.1 (u.2.1,u.2.2.1) * F j (s,u.1)) :=
      (hL.comp measurable_snd).mul (((hZ i).comp (by fun_prop : Measurable fun u : X × Atom X =>
        (u.1,(u.2.1,u.2.2.1)))).mul ((hF j).comp (by fun_prop : Measurable fun u : X × Atom X => (s,u.1))))
    calc
      _ = ∫⁻ y, ∫⁻ z, link ρ w s v z * (Z i y (z.1,z.2.1) * F j (s,y)) ∂m ∂lam := by
        apply lintegral_congr
        intro y
        change (∫⁻ z, link ρ w s v z * Z i y (z.1,z.2.1) ∂m) * F j (s,y) = _
        simp_rw [← mul_assoc]
        exact (lintegral_mul_const _ (hL.mul ((hZ i).comp (by fun_prop : Measurable fun z : Atom X =>
          (y,(z.1,z.2.1)))))).symm
      _ = _ := by
        rw [lintegral_lintegral_swap hJ.aemeasurable]
        apply lintegral_congr
        intro z
        exact lintegral_const_mul _ (((hZ i).comp (measurable_id.prodMk measurable_const :
          Measurable fun y : X => (y,(z.1,z.2.1)))).mul ((hF j).comp (measurable_const.prodMk measurable_id)))
  have hsplit (k : ℕ) (v : ℝ × X) (hv : s < v.1) :
      ∑ ij ∈ Finset.antidiagonal k, B ij.1 ij.2 v = F k v := by
    induction k generalizing v with
    | zero =>
      simp
      exact hg.lintegral_eq s v.1 v.2 hls hv
    | succ k ih =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp_rw [eS]
      let f := fun (ij : ℕ × ℕ) (z : Atom X) => link ρ w s v z * B ij.1 ij.2 (z.1,z.2.1)
      have hf (ij : ℕ × ℕ) : Measurable (f ij) :=
        ((measurable_link ρ w s hρ.measurable hw).comp (measurable_const.prodMk measurable_id)).mul
          ((hB ij.1 ij.2).comp (by fun_prop))
      change B 0 (k+1) v + ∑ ij ∈ Finset.antidiagonal k, ∫⁻ z, f ij z ∂m = _
      rw [← lintegral_finsetSum _ (fun ij _ => hf ij)]
      have h0 : B 0 (k+1) v = ∫⁻ z, linkThrough ρ w l v.1 v.2 s z * F k (z.1,z.2.1) ∂m :=
        lintegral_rho_mul_lintegral_link ρ w l hρ hw m ((hF k).comp (by fun_prop)) hv v.2
      have hZ0 : Measurable fun z : Atom X => linkThrough ρ w l v.1 v.2 s z * F k (z.1,z.2.1) :=
        ((measurable_linkThrough ρ w l hρ.measurable hw v.1 v.2).comp
          (measurable_const.prodMk measurable_id)).mul ((hF k).comp (by fun_prop))
      rw [h0,← lintegral_add_left hZ0]
      change (∫⁻ z, linkThrough ρ w l v.1 v.2 s z * F k (z.1,z.2.1) +
        ∑ ij ∈ Finset.antidiagonal k, f ij z ∂m) = ∫⁻ z, link ρ w l v z * F k (z.1,z.2.1) ∂m
      apply lintegral_congr_ae
      filter_upwards [hnull] with z hz
      dsimp only [f]
      rw [← Finset.mul_sum]
      by_cases hafter : s < z.1
      · rw [ih (z.1,z.2.1) hafter]
        simp only [linkThrough,link]
        split_ifs <;> simp_all <;> grind
      · simp only [linkThrough,link]
        split_ifs <;> simp_all <;> grind
  have hm (i j : ℕ) : Measurable fun y => Z i y q * F j (s,y) :=
    ((hZ i).comp (measurable_id.prodMk measurable_const)).mul ((hF j).comp (measurable_const.prodMk measurable_id))
  unfold solK sol
  change (∫⁻ y, (ENNReal.ofReal (Real.exp (-(c*(q.1-s)))) * ∑' i, Z i y q) *
    (ENNReal.ofReal (Real.exp (-(c*(s-l)))) * ∑' j, F j (s,y)) ∂lam) = _ * (∑' k, F k q)
  have he (y : X) : (ENNReal.ofReal (Real.exp (-(c*(q.1-s)))) * ∑' i, Z i y q) *
      (ENNReal.ofReal (Real.exp (-(c*(s-l)))) * ∑' j, F j (s,y)) =
      ENNReal.ofReal (Real.exp (-(c*(q.1-l)))) * (∑' i, ∑' j, Z i y q * F j (s,y)) := by
    rw [exp_split c l s q.1]
    simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    ac_rfl
  simp_rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (fun i => (Measurable.tsum (hm i)).aemeasurable),
    lintegral_tsum (fun j => (hm _ j).aemeasurable)]
  change _ * (∑' i, ∑' j, B i j q) = _
  rw [← tsum_sum_antidiagonal (fun ij => B ij.1 ij.2 q)]
  simp only [hsplit _ q hsq]
end StablePAM
