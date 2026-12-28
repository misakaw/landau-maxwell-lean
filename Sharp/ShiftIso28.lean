module
public import Sharp.MovingDensity28
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Shift

variable {d : ℕ}

/-- Entropy of the Gaussian smoothing is invariant under a volume-preserving
isometric change of coordinates. -/
theorem smooth_iso {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s)
    (_hμ : SecondMoments μ) (_hν : SecondMoments ν)
    {J : Space d ≃ᵐ Space d}
    (hJ : MeasurePreserving J μ ν) (hj : MeasurePreserving J volume volume)
    (hiso : ∀ x y, r2 (J x - J y) = r2 (x-y)) :
    Moving.H (law (logMix μ 1 s)) = Moving.H (law (logMix ν 1 s)) := by
  have hmix (x : Space d) : mix ν 1 s (J x) = mix μ 1 s x := by
    rw [mix, ← hJ.integral_comp' (fun y => kernel 1 s (J x) y), mix]
    apply integral_congr_ae
    filter_upwards with y
    simp only [kernel, gauss]
    simp only [one_smul]
    rw [hiso x y]
  have hdenμ : Density (mix μ 1 s) := density_mix (μ := μ) 1 hs
  have hdenν : Density (mix ν 1 s) := density_mix (μ := ν) 1 hs
  have hmeasμ : densityMeasure (mix μ 1 s) = law (logMix μ 1 s) := by
    rw [← densityOf_logMix (μ := μ) 1 hs]
    rfl
  have hmeasν : densityMeasure (mix ν 1 s) = law (logMix ν 1 s) := by
    rw [← densityOf_logMix (μ := ν) 1 hs]
    rfl
  have hHμ := Moving.H_eq hdenμ hmeasμ.symm
  have hHν := Moving.H_eq hdenν hmeasν.symm
  calc
    Moving.H (law (logMix μ 1 s)) = ∫ x, entropyIntegrand (mix μ 1 s) x := hHμ
    _ = ∫ x, entropyIntegrand (mix ν 1 s) (J x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [entropyIntegrand]
      rw [← hmix x]
    _ = ∫ x, entropyIntegrand (mix ν 1 s) x := hj.integral_comp' _
    _ = Moving.H (law (logMix ν 1 s)) := hHν.symm

/-- Translation of the underlying measure does not change the entropy after
Gaussian smoothing. -/
theorem smooth_sub {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s)
    (_hμ : SecondMoments μ) (_hν : SecondMoments ν) (a : Space d)
    (hshift : MeasurePreserving (fun x : Space d => x-a) μ ν) :
    Moving.H (law (logMix μ 1 s)) = Moving.H (law (logMix ν 1 s)) := by
  let J : Space d ≃ᵐ Space d := (Homeomorph.addRight (-a)).toMeasurableEquiv
  have hJ : MeasurePreserving J μ ν := by
    simpa [J, Homeomorph.addRight, sub_eq_add_neg] using hshift
  have hj : MeasurePreserving J volume volume := by
    simpa [J, Homeomorph.addRight, sub_eq_add_neg] using
      (measurePreserving_sub_right volume a)
  have hiso : ∀ x y, r2 (J x-J y) = r2 (x-y) := by
    intro x y
    simp [J, Homeomorph.addRight, sub_eq_add_neg, r2]
  exact smooth_iso hs _hμ _hν hJ hj hiso

end Shift
end
end Landau.Sharp
