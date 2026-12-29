module
public import Sharp.Flux29Supply
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flux
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Readout Grid)
open Stage Roll
open Chord (driftWidth)
variable {μ : Measure (Space d)} {T r t h s m : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {f : Space d → ℝ}

theorem scale_add (s h : ℝ) :
    scale (s+h) = Real.exp (-2*h)*scale s + scale h := by
  unfold scale
  rw [mul_add,Real.exp_add]
  ring

theorem drift_add (d : ℕ) (s h : ℝ) :
    driftWidth d (s+h) = Real.exp (-2*h)*driftWidth d s + thermalFactor d s*driftWidth d h := by
  rw [Chord.driftWidth_eq,Chord.driftWidth_eq,Chord.driftWidth_eq]
  unfold thermalFactor
  rw [mul_add,Real.exp_add,mul_add,Real.exp_add]
  ring

theorem clock_add (d : ℕ) (s h : ℝ) :
    fisherClock d (s+h) = Real.exp (-2*h)*fisherClock d s +
      (scale h - thermalFactor d s*driftWidth d h) := by
  have hd := drift_add d s h
  unfold Chord.driftWidth at hd ⊢
  linarith only [hd,scale_add s h]

/-- This estimate remains valid when some of the original diffusivities
vanish. No positive uniform ellipticity at the initial time is used. -/
theorem part_floor (hd : 2 ≤ d) (hμ : Standard μ) (s : ℝ) (hh : 0 < h) (b : Fin d) :
    scale h - thermalFactor d s*driftWidth d h ≤
      h*(2*diagonal μ s h b) := by
  rw [diagonal,← mul_assoc,mul_comm h,part_eq d hh,prescribed]
  have he := mul_nonneg (mul_nonneg (thermalFactor_pos d s).le
    (hμ.diffusivity_nonneg hd b)) (Chord.drift_pos hd hh).le
  linarith only [he]

#print axioms clock_add
#print axioms part_floor

end Flux
end
end Landau.Sharp
