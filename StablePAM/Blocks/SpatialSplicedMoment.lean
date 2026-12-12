import StablePAM.Blocks.SpatialCenteredMoment

/-! The uniform centered moment appearing in the thin-set and block constants. -/
open MeasureTheory ProbabilityTheory Set
namespace StablePAM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α β B q t : ℝ}

/-- The supremum over every positive coupling at most B and every spatial point on the
original noise law; at B = 1 this is the manuscript's M_q^*. -/
noncomputable def spatialSplicedMomentSup (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α B q t : ℝ) : ℝ :=
  sSup (range (fun z : Ioc (0:ℝ) B × (Fin d → ℝ) =>
    ∫ ω, |uStar α z.1.val (N ω) (t,z.2)-1|^q ∂P))

private lemma boundedMomentRange (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (ht : 0≤t) (hq : 1<q) (hqa : q<α) :
    1+8*Real.exp (levelRate d α B 1 (upperExponent d α) q*t) ∈
      upperBounds (range (fun z : Ioc (0:ℝ) B × (Fin d → ℝ) =>
        ∫ ω, |uStar α z.1.val (N ω) (t,z.2)-1|^q ∂P)) := by
  rintro _ ⟨⟨b,x⟩,rfl⟩
  exact (uStar_centered_q_moment_bounded hN ha ha2 hd b.property.1.le b.property.2 ht hq hqa x).2

/-- A finite bound on the exact supremum. -/
theorem spatialSplicedMomentSup_le (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hB : 0<B) (ht : 0≤t) (hq : 1<q) (hqa : q<α) :
    spatialSplicedMomentSup N P α B q t ≤ 1+8*Real.exp (levelRate d α B 1 (upperExponent d α) q*t) := by
  apply csSup_le _ (boundedMomentRange hN ha ha2 hd ht hq hqa)
  exact ⟨_,mem_range_self (⟨B,hB,le_rfl⟩,0)⟩

theorem integral_abs_uStar_rpow_le_spatialSplicedMomentSup (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hβ : 0<β) (hβB : β≤B)
    (ht : 0≤t) (hq : 1<q) (hqa : q<α) (x : Fin d → ℝ) :
    (∫ ω, |uStar α β (N ω) (t,x)-1|^q ∂P) ≤ spatialSplicedMomentSup N P α B q t := by
  unfold spatialSplicedMomentSup
  apply le_csSup ⟨_,boundedMomentRange hN ha ha2 hd ht hq hqa⟩
  exact ⟨(⟨β,hβ,hβB⟩,x),rfl⟩

theorem spatialSplicedMomentSup_nonneg (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (ha2 : α<2) (hd : (d:ℝ)*(α-1)/2<1) (hB : 0<B) (ht : 0≤t) (hq : 1<q) (hqa : q<α) :
    0 ≤ spatialSplicedMomentSup N P α B q t :=
  (integral_nonneg (fun ω => Real.rpow_nonneg (abs_nonneg (uStar α B (N ω) (t,0)-1)) q)).trans
    (integral_abs_uStar_rpow_le_spatialSplicedMomentSup hN ha ha2 hd hB le_rfl ht hq hqa 0)

end StablePAM
