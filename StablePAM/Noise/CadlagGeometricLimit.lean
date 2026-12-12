import StablePAM.Noise.SharpNoiseCutoffPath

/-! Locally uniform geometric limits of càdlàg paths, including measurably selectable pointwise limits. -/
open Set Filter
open scoped Topology
namespace StablePAM.SectionFour

theorem cadlag_le_on_rational_grid {f : ℝ → ℝ} (hf : IsCadlag f) {T ε : ℝ}
    (h : ∀ q : ℚ, |f (min T (q:ℝ))| ≤ ε) (s : ℝ) (hs : s ≤ T) : |f s| ≤ ε := by
  rcases hs.eq_or_lt with rfl|hst
  · obtain ⟨n,hn⟩ := exists_nat_ge s
    simpa only [Rat.cast_natCast,min_eq_left hn] using h (n:ℚ)
  by_contra! hbad
  have hh := ((isRightContinuous_iff_continuousWithinAt_Ici.mp hf.1) s).norm
  have he : {x | ε < |f x|} ∈ 𝓝[≥] s := (show Tendsto (fun x => |f x|) (𝓝[≥] s) (𝓝 |f s|) from hh) (Ioi_mem_nhds hbad)
  obtain ⟨v,hv,hinc⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hst).mp he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hv.1
  have hqT := hq'.le.trans hv.2
  exact (not_lt_of_ge (by simpa only [min_eq_right hqT] using h q)) (hinc ⟨hq.le,hq'⟩)

private theorem geo_tail {f : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≥ n, dist (f k) (f (k+1)) ≤ (1/2:ℝ)^k) :
    Tendsto f atTop (𝓝 (liminf f atTop)) ∧ dist (f n) (liminf f atTop) ≤ 2*(1/2:ℝ)^n := by
  have hh (m : ℕ) : dist (f (m+n)) (f (m+1+n)) ≤ (1/2:ℝ)^n*(1/2:ℝ)^m := by
    simpa only [show m+1+n = m+n+1 by omega,pow_add,mul_comm ((1/2:ℝ)^m)] using h (m+n) (by omega)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun m => f (m+n)) (1/2:ℝ)
    ((1/2:ℝ)^n) (by norm_num) hh)
  have htx := (tendsto_add_atTop_iff_nat n).mp hx
  rw [htx.liminf_eq]
  refine ⟨htx,?_⟩
  have H := dist_le_of_le_geometric_of_tendsto₀ (f := fun m => f (m+n)) (1/2:ℝ) ((1/2:ℝ)^n) (by norm_num) hh hx
  simp only [Nat.zero_add] at H
  apply H.trans_eq; ring

/-- The growing horizons may exhaust the real line. Finitely many early increments are immaterial. -/
theorem cadlag_geometric_limit (F : ℕ → ℝ → ℝ) (hF : ∀ n, IsCadlag (F n))
    (hg : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s ≤ (n:ℝ) → |F (n+1) s - F n s| ≤ (1/2:ℝ)^n) :
    let f := fun s => liminf (fun n => F n s) atTop
    (∀ s, Tendsto (fun n => F n s) atTop (𝓝 (f s))) ∧ IsCadlag f := by
  let f := fun s => liminf (fun n => F n s) atTop
  obtain ⟨K,hK⟩ := hg.exists_forall_of_atTop
  have H (T : ℝ) : ∀ᶠ n in atTop, ∀ s ≤ T,
      Tendsto (fun k => F k s) atTop (𝓝 (f s)) ∧ dist (F n s) (f s) ≤ 2*(1/2:ℝ)^n := by
    obtain ⟨j,hj⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop K,eventually_ge_atTop j] with n hnk hnj
    intro s hs
    apply geo_tail
    intro k hk
    have hreal : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hnj.trans hk
    simpa only [Real.dist_eq,abs_sub_comm (F k s)] using hK k (hnk.trans hk) s (hs.trans (hj.trans hreal))
  have approx (T ε : ℝ) (hε : 0<ε) : ∃ n, ∀ s ≤ T,dist (F n s) (f s) < ε := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul 2
    rw [mul_zero] at h0
    obtain ⟨n,hn,hd⟩ := ((H T).and (h0.eventually (gt_mem_nhds hε))).exists
    exact ⟨n,fun s hs => (hn s hs).2.trans_lt hd⟩
  refine ⟨fun s => ((H s).exists.choose_spec s le_rfl).1,⟨?_,?_⟩⟩
  · apply isRightContinuous_iff_continuousWithinAt_Ici.mpr
    intro s
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := approx (s+1) (ε/3) (by positivity)
    have hc := Metric.tendsto_nhds.mp ((isRightContinuous_iff_continuousWithinAt_Ici.mp (hF n).1) s) (ε/3) (by positivity)
    filter_upwards [hc,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s < s+1 by linarith))] with x hx hxt
    exact (dist_triangle4 (f x) (F n x) (F n s) (f s)).trans_lt (by
      linarith only [dist_comm (f x) (F n x),hn x (le_of_lt hxt),hx,hn s (by linarith)])
  · intro s
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨n,hn⟩ := approx s (ε/5) (by positivity)
    obtain ⟨x,hx⟩ := (hF n).2 s
    refine ⟨Metric.ball x (2*ε/5),?_,?_⟩
    · change ∀ᶠ y in 𝓝[<] s, f y ∈ Metric.ball x (2*ε/5)
      filter_upwards [Metric.tendsto_nhds.mp hx (ε/5) (by positivity),self_mem_nhdsWithin] with y hy hys
      change dist (f y) x < 2*ε/5
      rw [dist_comm] at hy
      have hny := hn y (show y ≤ s from le_of_lt hys)
      rw [dist_comm] at hny
      exact (dist_triangle (f y) (F n y) x).trans_lt (by linarith only [hy,hny,dist_comm x (F n y)])
    · intro u hu v hv
      have h₁ := Metric.mem_ball.mp hu
      have h₂ := Metric.mem_ball.mp hv
      exact (dist_triangle u x v).trans_lt (by linarith only [h₁,h₂,dist_comm x v,hε])

end StablePAM.SectionFour
