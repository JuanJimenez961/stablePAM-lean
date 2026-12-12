import StablePAM.Blocks.SpatialExitBarrier
import StablePAM.Blocks.SpatialBlockCounting

/-! Heat mass retained inside a buffered spatial block. -/
open MeasureTheory Set Real
open Filter
open scoped ENNReal Topology
namespace StablePAM

/-- Gaussian heat mass outside a set which contains the coordinate cube about its center. -/
theorem heat_mass_outside_cube_le {d : ℕ} {u L : ℝ} (hu : 0<u) (hL : 0≤L)
    {U : Set (Fin d → ℝ)} (hU : MeasurableSet U) {x : Fin d → ℝ}
    (hin : ∀ y, (∀ i, |y i-x i|<L) → y∈U) :
    (∫⁻ y in Uᶜ, heat u x y) ≤ ENNReal.ofReal (2*(d:ℝ)*exp (-(L^2)/(2*u))) := by
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (2*(d:ℝ)*exp (-(L^2)/(2*v))))
      (𝓝[>] u) (𝓝 (ENNReal.ofReal (2*(d:ℝ)*exp (-(L^2)/(2*u))))) :=
    (show ContinuousAt (fun v : ℝ => ENNReal.ofReal (2*(d:ℝ)*exp (-(L^2)/(2*v)))) u by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      fun_prop (disch := positivity)).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with v (hv : u < v)
  let H := spatialExitBarrier x (L/v) L
  have hv0 := hu.trans hv
  have hs : v-u < v := by linarith
  have harm := (spatialExitBarrier_harmonic x (L/v) L).lintegral_eq (v-u) v x (sub_pos.mpr hv) hs
  rw [show v-(v-u)=u by ring] at harm
  calc
    (∫⁻ y in Uᶜ, heat u x y) ≤ ∫⁻ y in Uᶜ, heat u x y * H (v-u,y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin d → ℝ))) hU.compl] with y hy
      have hB := one_le_spatialExitBarrier x y (div_nonneg hL hv0.le) (sub_nonneg.mpr hv.le)
        (fun h => hy (hin y h))
      simpa using mul_le_mul_right hB (heat u x y)
    _ ≤ ∫⁻ y, heat u x y * H (v-u,y) := setLIntegral_le_lintegral _ _
    _ = _ := harm.trans (spatialExitBarrier_at_center x hv0)

/-- The heat mass in a buffered set is uniformly close to one until time t. -/
theorem one_sub_gaussian_le_heat_mass {d : ℕ} {u t L : ℝ} (hu : 0<u) (hut : u≤t) (hL : 0≤L)
    {U : Set (Fin d → ℝ)} (hU : MeasurableSet U) {x : Fin d → ℝ}
    (hin : ∀ y, (∀ i, |y i-x i|<L) → y∈U) :
    1 - 2*(d:ℝ)*exp (-(L^2)/(2*t)) ≤ (∫⁻ y in U, heat u x y).toReal := by
  have full := heat_lintegral_eq_one hu x
  have bound (V : Set (Fin d → ℝ)) : (∫⁻ y in V, heat u x y) ≤ 1 :=
    (setLIntegral_le_lintegral _ _).trans_eq full
  have fin (V : Set (Fin d → ℝ)) := (bound V).trans_lt ENNReal.one_lt_top
  have mass := congrArg ENNReal.toReal ((lintegral_add_compl (μ := volume) (fun y => heat u x y) hU).trans full)
  rw [ENNReal.toReal_add (fin _).ne (fin _).ne,ENNReal.toReal_one] at mass
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heat_mass_outside_cube_le hu hL hU hin)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  have he : -(L^2)/(2*u) ≤ -(L^2)/(2*t) := by
    rw [div_le_div_iff₀ (by positivity) (by have := hu.trans_le hut; positivity)]
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hut)]
  linarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity : (0:ℝ) ≤ 2*d)]

lemma spatialBlockCore_twice_ball_subset_core {d : ℕ} {b L : ℝ} {k : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ spatialBlockCore b (2*L) k) (y : Fin d → ℝ)
    (hy : ∀ i, |y i-x i|<L) : y ∈ spatialBlockCore b L k := by
  intro i hi; have h := hx i hi; have h' := abs_lt.mp (hy i)
  change b*(k i:ℝ)+2*L < x i ∧ x i < b*((k i:ℝ)+1)-2*L at h
  change b*(k i:ℝ)+L < y i ∧ y i < b*((k i:ℝ)+1)-L; constructor <;> linarith

/-- Heat starting anywhere in a retained unit cell stays inside its block core
with the manuscript's Gaussian error. -/
theorem spatialUnitCell_retained_heat_mass {d : ℕ} {b L u t : ℝ} {k c : Fin d → ℤ}
    (hu : 0<u) (hut : u≤t) (hL : 0≤L) (hc : c∈spatialUnitCells b L k)
    {x : Fin d → ℝ} (hx : x∈spatialGridCell 1 c) :
    1 - 2*(d:ℝ)*exp (-(L^2)/(2*t)) ≤
      (∫⁻ y in spatialBlockCore b L k, heat u x y).toReal :=
  one_sub_gaussian_le_heat_mass hu hut hL (measurableSet_spatialBlockCore ..)
    (spatialBlockCore_twice_ball_subset_core (spatialUnitCell_subset_bufferedCore hc hx))


/-- An explicit positive lower bound for the heat kernel between two points of a
unit cell when the time gap lies between t/3 and t/2. -/
theorem unit_cell_heat_lower {d : ℕ} {t u : ℝ} (ht : 0<t) (hlo : t/3≤u) (hhi : u≤t/2)
    {c : Fin d → ℤ} {x y : Fin d → ℝ} (hx : x∈spatialGridCell 1 c) (hy : y∈spatialGridCell 1 c) :
    (Real.sqrt (Real.pi*t))⁻¹^d * exp (-(3*(d:ℝ))/(2*t)) ≤ (heat u x y).toReal := by
  have hu : 0<u := by linarith
  have hsq (i : Fin d) : (x i-y i)^2≤1 := by
    have hx' := hx i (mem_univ _); have hy' := hy i (mem_univ _)
    change 1*(c i:ℝ) ≤ x i ∧ x i<1*((c i:ℝ)+1) at hx'
    change 1*(c i:ℝ) ≤ y i ∧ y i<1*((c i:ℝ)+1) at hy'
    have H : -1 ≤ x i-y i := by linarith
    have H' : x i-y i ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr H') (sub_nonneg.mpr H)]
  have hs : (∑ i, (x i-y i)^2) ≤ (d:ℝ) := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsq i)
  rw [heat_eq,ENNReal.toReal_ofReal (by positivity)]
  apply mul_le_mul _ _ (exp_pos _).le (pow_nonneg (by positivity) _)
  · apply pow_le_pow_left₀ (by positivity)
    apply inv_anti₀ (by positivity) (sqrt_le_sqrt _)
    nlinarith [mul_nonneg (Real.pi_pos.le) (sub_nonneg.mpr hhi)]
  · apply exp_le_exp.mpr; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have H := mul_le_mul_of_nonneg_right hlo (by positivity : 0≤(d:ℝ))
    nlinarith [mul_le_mul_of_nonneg_right hs ht.le]

end StablePAM
