module
public import Sharp.Slide28Move
public import Sharp.ObservationLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.style.haveILetI false

namespace Half

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {t : ℝ}

/-- The residual velocity in the original time realization, translated by a
fixed comparison vector. -/
def V (E : Experiment d) (μ : Measure (Space d)) (t : ℝ)
    (v u : Space d) (p : Records d) : Space d :=
  Shift.source E μ t v p - Shift.source E μ t 0 p - u

theorem speed (E : Experiment d) (hd : 2 ≤ d) (hn : Standard μ)
    (ht : 0 < t) (v u : Space d) :
    speedSq E.P (V E μ t v u) =
      speedSq E.P (fun p => Shift.clockRayVelocity E μ t v p - u) := by
  let β : ℝ := bandClock d 0 t
  have hβ : 0 < β := bandClock_pos_of_pos hd le_rfl zero_le_one ht
  let R : ℝ → Measure (Space d) := fun s => tagResidualCurve μ 0 (s • v) t
  let M : ℝ → Measure (Space d) := fun s => law (logMix (R s) 1 β)
  have hlin (s : ℝ) :
      LinearLaw (tagResidual μ 0) (tagResidualCurve μ 0 (s • v)) := by
    exact tagResidualSystem_linear_solution hn hd le_rfl
      (fun i => hn.diffusivity_nonneg hd i) (s • v)
  have hRprob (s : ℝ) : IsProbabilityMeasure (R s) := (hlin s).prob t ht.le
  have hMprob (s : ℝ) : IsProbabilityMeasure (M s) := by
    letI : IsProbabilityMeasure (R s) := hRprob s
    simpa [M] using (prob_logMix (μ := R s) (r := 1) hβ)
  have hMoms (s : ℝ) : SecondMoments (M s) := by
    letI : IsProbabilityMeasure (R s) := hRprob s
    simpa [M, R] using (hlin s).second t ht.le |>.mixed_moments 1 hβ

  let X (s : ℝ) (p : Records d × Space d) : Space d :=
    observe (Shift.source E μ t (s • v)) 1 p
  let Y (s : ℝ) (p : Records d) : Space d := Shift.clockRay E μ t 0 v s p
  let Xc (s : ℝ) (p : Records d × Space d) : Space d := X s p - s • u
  let Yc (s : ℝ) (p : Records d) : Space d := Y s p - s • u
  have hXpres (s : ℝ) :
      MeasurePreserving (X s) (E.P.prod (normalNoise d β)) (M s) := by
    letI : IsProbabilityMeasure (R s) := hRprob s
    have hs := Shift.source_preserving E μ t ht.le (s • v)
    have hh := observe_law hs 1 hβ
    simpa [M, R] using hh
  have hYpres (s : ℝ) : MeasurePreserving (Y s) E.P (M s) := by
    letI : IsProbabilityMeasure (R s) := hRprob s
    simpa [Y, M, R] using
      (Shift.clockRay_preserving E hd hn ht (0:Space d) v s)

  let q (s : ℝ) : ℝ :=
    ∑ i, (diagonal (M s) i - 2*(s*u i)*firstMoment (M s) i + (s*u i)^2)
  have hshiftMean (s : ℝ) :
      Mean (M s) (q s) (fun y => r2 (y - s • u)) := by
    letI : IsProbabilityMeasure (M s) := hMprob s
    have hc (i : Fin d) :
        Mean (M s)
          (diagonal (M s) i - 2*(s*u i)*firstMoment (M s) i + (s*u i)^2)
          (fun y => (y i - s*u i)^2) := by
      have h₁ : Mean (M s) (firstMoment (M s) i) (fun y => y i) :=
        ⟨(hMoms s).velocity i |>.integrable (by norm_num), rfl⟩
      have h₂ : Mean (M s) (diagonal (M s) i) (fun y => y i^2) :=
        (hMoms s).mean_second i
      have h₃ : Mean (M s) ((s*u i)^2) (fun _ => (s*u i)^2) := Mean.const _
      have hh := (h₂.sub (h₁.scale (2*(s*u i)))).add h₃
      refine ⟨hh.integrable.congr (ae_of_all _ fun y => ?_), ?_⟩
      · ring
      · calc
          (∫ y, (y i - s*u i)^2 ∂M s) =
              ∫ y, y i^2 - 2*(s*u i)*y i + (s*u i)^2 ∂M s := by
            apply integral_congr_ae
            exact ae_of_all _ fun y => by ring
          _ = diagonal (M s) i - 2*(s*u i)*firstMoment (M s) i + (s*u i)^2 := hh.value
    have hh := Mean.univ hc
    simpa [q, r2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hh
  have hXmean (s : ℝ) :
      Mean (E.P.prod (normalNoise d β)) (q s) (fun p => r2 (Xc s p)) := by
    simpa [Xc] using (hshiftMean s).preserving (hXpres s)
  have hYmean (s : ℝ) :
      Mean E.P (q s) (fun p => r2 (Yc s p)) := by
    simpa [Yc] using (hshiftMean s).preserving (hYpres s)

  have hVmem (i : Fin d) : MemLp (fun p => V E μ t v u p i) 2 E.P := by
    have hlinV := tagResidualSystem_linear_solution hn hd le_rfl
      (fun j => hn.diffusivity_nonneg hd j) v
    have hlin0 := tagResidualSystem_linear_solution hn hd le_rfl
      (fun j => hn.diffusivity_nonneg hd j) (0:Space d)
    have h₁ : MemLp (fun p => Shift.source E μ t v p i) 2 E.P :=
      (hlinV.second t ht.le).velocity i |>.comp_measurePreserving
        (Shift.source_preserving E μ t ht.le v)
    have h₀ : MemLp (fun p => Shift.source E μ t 0 p i) 2 E.P :=
      (hlin0.second t ht.le).velocity i |>.comp_measurePreserving
        (Shift.source_preserving E μ t ht.le (0:Space d))
    change MemLp (fun p => Shift.source E μ t v p i - Shift.source E μ t 0 p i - u i) 2 E.P
    exact (h₁.sub h₀).sub (memLp_const (u i))
  have hWmem (i : Fin d) :
      MemLp (fun p => (Shift.clockRayVelocity E μ t v p - u) i) 2 E.P := by
    have h₁ : MemLp (fun p => Y 1 p i) 2 E.P :=
      (hMoms 1).velocity i |>.comp_measurePreserving (hYpres 1)
    have h₀ : MemLp (fun p => Y 0 p i) 2 E.P :=
      (hMoms 0).velocity i |>.comp_measurePreserving (hYpres 0)
    have hpath (p : Records d) : Y 1 p - Y 0 p = Shift.clockRayVelocity E μ t v p := by
      simpa [Y] using (Shift.clockRay_path E μ t 0 v 0 1 p)
    have hdiff : MemLp (fun p => (Y 1 p - Y 0 p) i) 2 E.P := h₁.sub h₀
    have hconst : MemLp (fun _ : Records d => u i) 2 E.P := memLp_const (u i)
    have hh := hdiff.sub hconst
    have heq : (fun p => (Shift.clockRayVelocity E μ t v p - u) i) =ᵐ[E.P]
        (fun p => (Y 1 p - Y 0 p) i - u i) := by
      filter_upwards with p
      have hp := congrFun (hpath p) i
      simp only [Pi.sub_apply] at hp ⊢
      rw [hp]
    exact (memLp_congr_ae heq).mpr hh

  have hVmean : Mean E.P (speedSq E.P (V E μ t v u))
      (fun p => r2 (V E μ t v u p)) := by
    unfold speedSq
    simpa [r2] using Mean.univ (fun i => ⟨(hVmem i).integrable_sq, rfl⟩)
  have hWmean : Mean E.P
      (speedSq E.P (fun p => Shift.clockRayVelocity E μ t v p - u))
      (fun p => r2 (Shift.clockRayVelocity E μ t v p - u)) := by
    unfold speedSq
    simpa [r2] using Mean.univ (fun i => ⟨(hWmem i).integrable_sq, rfl⟩)
  have hNprob : IsProbabilityMeasure (normalNoise d β) := normalNoise_prob d hβ
  letI : IsProbabilityMeasure (normalNoise d β) := hNprob
  have hVprod := hVmean.preserving
    (measurePreserving_fst (ν := normalNoise d β))

  have hXpath (s : ℝ) (p : Records d × Space d) :
      Xc s p - Xc 0 p = s • V E μ t v u p.1 := by
    have hresp : Shift.source E μ t (s • v) p.1 - Shift.source E μ t 0 p.1 =
        s • (Shift.source E μ t v p.1 - Shift.source E μ t 0 p.1) := by
      have hs := Shift.source_aff E μ t (0:Space d) v p.1 s
      simp only [zero_add] at hs
      unfold Shift.disturbance at hs
      calc
        Shift.source E μ t (s • v) p.1 - Shift.source E μ t 0 p.1 =
            (Shift.source E μ t (s • v) p.1 - s • v) + s • v -
              Shift.source E μ t 0 p.1 := by module
        _ = Shift.source E μ t 0 p.1 +
              s • (Shift.source E μ t v p.1 - Shift.source E μ t 0 p.1 - v) +
              s • v - Shift.source E μ t 0 p.1 := by rw [hs]
        _ = s • (Shift.source E μ t v p.1 - Shift.source E μ t 0 p.1) := by module
    dsimp [Xc, X, observe]
    simp only [one_smul, zero_smul, sub_zero]
    unfold V
    calc
      p.2 + Shift.source E μ t (s • v) p.1 - s • u -
          (p.2 + Shift.source E μ t 0 p.1) =
          (Shift.source E μ t (s • v) p.1 - Shift.source E μ t 0 p.1) - s • u := by
            module
      _ = s • (Shift.source E μ t v p.1 - Shift.source E μ t 0 p.1) - s • u := by
            rw [hresp]
      _ = s • (Shift.source E μ t v p.1 - Shift.source E μ t 0 p.1 - u) := by
            module
  have hYpath (s : ℝ) (p : Records d) :
      Yc s p - Yc 0 p = s • (Shift.clockRayVelocity E μ t v p - u) := by
    have hh := Shift.clockRay_path E μ t (0:Space d) v 0 s p
    have hpath : Y s p - Y 0 p = s • Shift.clockRayVelocity E μ t v p := by
      simpa [Y, sub_zero] using hh
    calc
      (Y s p - s • u) - (Y 0 p - (0:ℝ) • u) =
          (Y s p - Y 0 p) - s • u := by module
      _ = s • Shift.clockRayVelocity E μ t v p - s • u := by rw [hpath]
      _ = s • (Shift.clockRayVelocity E μ t v p - u) := by module

  have hXplus (p : Records d × Space d) : Xc 1 p = Xc 0 p + V E μ t v u p.1 := by
    have hh := hXpath 1 p
    have hh' : Xc 1 p = V E μ t v u p.1 + Xc 0 p :=
      sub_eq_iff_eq_add.mp (by simpa [one_smul] using hh)
    calc
      Xc 1 p = V E μ t v u p.1 + Xc 0 p := hh'
      _ = Xc 0 p + V E μ t v u p.1 := by abel
  have hXminus (p : Records d × Space d) : Xc (-1) p = Xc 0 p - V E μ t v u p.1 := by
    have hh := hXpath (-1) p
    have hh' : Xc (-1) p = -V E μ t v u p.1 + Xc 0 p :=
      sub_eq_iff_eq_add.mp (by simpa [neg_one_smul] using hh)
    calc
      Xc (-1) p = -V E μ t v u p.1 + Xc 0 p := hh'
      _ = Xc 0 p - V E μ t v u p.1 := by abel
  have hYplus (p : Records d) :
      Yc 1 p = Yc 0 p + (Shift.clockRayVelocity E μ t v p - u) := by
    have hh := hYpath 1 p
    have hh' : Yc 1 p = (Shift.clockRayVelocity E μ t v p - u) + Yc 0 p :=
      sub_eq_iff_eq_add.mp (by simpa [one_smul] using hh)
    calc
      Yc 1 p = (Shift.clockRayVelocity E μ t v p - u) + Yc 0 p := hh'
      _ = Yc 0 p + (Shift.clockRayVelocity E μ t v p - u) := by abel
  have hYminus (p : Records d) :
      Yc (-1) p = Yc 0 p - (Shift.clockRayVelocity E μ t v p - u) := by
    have hh := hYpath (-1) p
    have hh' : Yc (-1) p = -(Shift.clockRayVelocity E μ t v p - u) + Yc 0 p :=
      sub_eq_iff_eq_add.mp (by simpa [neg_one_smul] using hh)
    calc
      Yc (-1) p = -(Shift.clockRayVelocity E μ t v p - u) + Yc 0 p := hh'
      _ = Yc 0 p - (Shift.clockRayVelocity E μ t v p - u) := by abel

  have hXcombo : Mean (E.P.prod (normalNoise d β))
      ((q 1 + q (-1))/2 - q 0)
      (fun p => (r2 (Xc 1 p) + r2 (Xc (-1) p))/2 - r2 (Xc 0 p)) :=
    ((hXmean 1).add (hXmean (-1))).div 2 |>.sub (hXmean 0)
  have hYcombo : Mean E.P ((q 1 + q (-1))/2 - q 0)
      (fun p => (r2 (Yc 1 p) + r2 (Yc (-1) p))/2 - r2 (Yc 0 p)) :=
    ((hYmean 1).add (hYmean (-1))).div 2 |>.sub (hYmean 0)
  have hVcoeff := hVprod.eq hXcombo (fun p => by
    rw [hXplus p, hXminus p]
    have hh := symmetric_cost (Xc 0 p) (V E μ t v u p.1)
    linarith)
  have hWcoeff := hWmean.eq hYcombo (fun p => by
    rw [hYplus p, hYminus p]
    have hh := symmetric_cost (Yc 0 p) (Shift.clockRayVelocity E μ t v p - u)
    linarith)
  exact hVcoeff.trans hWcoeff.symm

#print axioms speed

end Half
end
end Landau.Sharp
