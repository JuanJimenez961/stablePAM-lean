import StablePAM.Solution.Stationary
import StablePAM.Comparison.ComparisonMarks
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Parabolic change of scale for the stable Poisson intensity and the truncated PAM. -/
open MeasureTheory ProbabilityTheory Set ENNReal Real
namespace StablePAM

noncomputable def parabolicAtom (d : ℕ) {k w : ℝ} (hk : 0<k) (hw : 0<w) :
    Atom (Fin d → ℝ) ≃ᵐ Atom (Fin d → ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.smul₀ (k^2) (pow_ne_zero _ hk.ne'))
    (MeasurableEquiv.prodCongr (MeasurableEquiv.smul₀ k hk.ne') (MeasurableEquiv.smul₀ w hw.ne'))

theorem volume_map_spaceScale {d : ℕ} {k : ℝ} (hk : 0<k) :
    (volume : Measure (Fin d → ℝ)).map (k • ·) = ENNReal.ofReal ((k^d)⁻¹) • volume := by
  rw [Measure.map_addHaar_smul volume hk.ne']
  simp [Module.finrank_pi,abs_of_pos hk]

theorem intensity_map_parabolicAtom {d : ℕ} {α k w : ℝ} (hα : 0≤α) (hk : 0<k) (hw : 0<w)
    (hwα : w^α = k^(d+2)) : (intensity d α).map (parabolicAtom d hk hw) = intensity d α := by
  change (((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))).map
    (Prod.map ((k^2)*·) (Prod.map (k • ·) (w*·)))) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (pow_ne_zero 2 hk.ne'),volume_map_spaceScale hk,map_mul_levyMeasure hα hw,
    Measure.prod_smul_left,Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_smul_right,Measure.prod_smul_right,smul_smul,smul_smul]
  simp only [hwα,abs_of_pos (inv_pos.mpr (pow_pos hk 2)),← ENNReal.ofReal_mul (by positivity : 0≤(k^2)⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0≤(k^2)⁻¹*(k^d)⁻¹),pow_add]
  rw [show (k^2)⁻¹*(k^d)⁻¹*(k^d*k^2)=1 by field_simp,ENNReal.ofReal_one,one_smul]
  rfl

theorem heat1_parabolic {k : ℝ} (hk : 0<k) (s x : ℝ) :
    heat1 (k^2*s) (k*x) = k⁻¹*heat1 s x := by
  unfold heat1
  rw [show 2*π*(k^2*s)=k^2*(2*π*s) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le,
    show -(k*x)^2/(2*(k^2*s))= -x^2/(2*s) by field_simp <;> ring]
  ring

theorem heat_parabolic {d : ℕ} {k : ℝ} (hk : 0<k) (s : ℝ) (x y : Fin d → ℝ) :
    heat (k^2*s) (k • x) (k • y) = ENNReal.ofReal ((k^d)⁻¹) * heat s x y := by
  unfold heat
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,heat1_parabolic hk,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,ENNReal.ofReal_mul (by positivity : 0≤(k^d)⁻¹)]

variable {d : ℕ} {α k w β a : ℝ}

theorem link_parabolic (hk : 0<k) (hw : 0<w) (q : ℝ × (Fin d → ℝ)) (p : Atom (Fin d → ℝ)) :
    link heat (weightTop (k^d/w*β) (w*a)) 0 (k^2*q.1,k • q.2) (parabolicAtom d hk hw p) =
      link heat (weightTop β a) 0 q p := by
  change (if 0 < k^2*p.1 ∧ k^2*p.1 < k^2*q.1 then
    weightTop (k^d/w*β) (w*a) (w*p.2.2) * heat (k^2*q.1-k^2*p.1) (k • q.2) (k • p.2.1) else 0) = _
  simp only [link,mul_pos_iff_of_pos_left (pow_pos hk 2),mul_lt_mul_iff_right₀ (pow_pos hk 2),
    ← mul_sub,heat_parabolic hk,weightTop]
  by_cases h : 0 < p.1 ∧ p.1 < q.1 <;> simp only [h,if_pos,if_false]
  by_cases hz : a < p.2.2
  · rw [indicator_of_mem (mul_lt_mul_of_pos_left hz hw : w*p.2.2 ∈ Ioi (w*a)),indicator_of_mem hz]
    have ee : k^d/w*β*(w*p.2.2) = k^d*(β*p.2.2) := by field_simp <;> ring
    rw [ee,ENNReal.ofReal_mul (pow_pos hk d).le]
    rw [mul_mul_mul_comm,← ENNReal.ofReal_mul (pow_pos hk d).le,
      mul_inv_cancel₀ (pow_ne_zero d hk.ne'),ENNReal.ofReal_one,one_mul]
  · rw [indicator_of_notMem (fun h => hz ((mul_lt_mul_iff_right₀ hw).mp h)),indicator_of_notMem hz,zero_mul,zero_mul]

theorem chain_parabolic (hk : 0<k) (hw : 0<w) (n : Measure (Atom (Fin d → ℝ))) (j : ℕ)
    (q : ℝ × (Fin d → ℝ)) : chain heat (weightTop (k^d/w*β) (w*a)) 0 (fun _ => 1)
    (n.map (parabolicAtom d hk hw)) j (k^2*q.1,k • q.2) = chain heat (weightTop β a) 0 (fun _ => 1) n j q := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    simp only [chain,lintegral_map_equiv,link_parabolic hk hw]
    apply lintegral_congr; intro p
    rw [show ((parabolicAtom d hk hw p).1,(parabolicAtom d hk hw p).2.1) = (k^2*p.1,k • p.2.1) from rfl,ih (p.1,p.2.1)]

theorem cutoffSolTop_parabolic (hk : 0<k) (hw : 0<w) (hwα : w^α=k^(d+2)) (ha : 0<a)
    (n : Measure (Atom (Fin d → ℝ))) (q : ℝ × (Fin d → ℝ)) :
    cutoffSolTop α (k^d/w*β) (w*a) (n.map (parabolicAtom d hk hw)) (k^2*q.1,k • q.2) =
    cutoffSolTop α β a n q := by
  have he : w^(1-α) = w / k^(d+2) := by rw [Real.rpow_sub hw,Real.rpow_one,hwα]
  have hm : massTop α (k^d/w*β) (w*a)*k^2 = massTop α β a := by
    unfold massTop
    rw [Real.mul_rpow hw.le ha.le,he,pow_add]
    field_simp <;> ring
  simp only [cutoffSolTop,sol,sub_zero,← mul_assoc,hm,chain_parabolic hk hw]

end StablePAM
