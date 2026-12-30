module
public import Sharp.Delta29Jets
public import Sharp.Rill29Calibrate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Delta
variable {d : ℕ}

open Facet (Datum exactData params)
open Dual.SplitHeat.BeamModel (beta)
open Sill (Frame)
variable {j v s t ξ : ℝ} {Z C : ℝ → ℝ}

open Dual.SplitHeat
open Landau.Dynamics Landau.Velocity.Walk
open Vista (damp clock)
open Arch (time cutoff rewind)
open Intrinsic (baseVar)
variable {l : ℝ}

/-- Two scalar identities along the physical clock. No derivative
of the constituent functions is needed here. -/
structure ClockData (d : ℕ) (Z C : ℝ → ℝ) : Prop where
  first : ∀ ξ ∈ Ioo (0:ℝ) 1,
    Intrinsic.width d ξ * Z (Intrinsic.width d ξ) = ξ
  second : ∀ ξ ∈ Ioo (0:ℝ) 1,
    (1+beta d)*Intrinsic.width d ξ^2*C (Intrinsic.width d ξ) =
      ξ-Chord.driftWidth d (time ξ)

def actual (d : ℕ) (v : ℝ) (Z C : ℝ → ℝ) (ξ : ℝ) :=
  data (beta d) v Z C (Intrinsic.width d ξ)

variable (h : ClockData d Z C) (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1)

theorem B (d : ℕ) (v : ℝ) (Z C : ℝ → ℝ) (ξ : ℝ) :
    (actual d v Z C ξ).B = cutoff d (Intrinsic.width d ξ) := rfl

include hd
theorem B_pos (ξ : ℝ) (v : ℝ) (Z C : ℝ → ℝ) : 0 < (actual d v Z C ξ).B := by
  rw [B,Intrinsic.width, Arch.cutoff_clock hd]
  exact Vista.damp_pos _ _

omit hd
include h hξ

theorem ClockData.u_eq (v : ℝ) : (actual d v Z C ξ).u = 1-ξ := by
  exact congrArg (fun t : ℝ => 1-t) (h.first ξ hξ)

theorem ClockData.F_eq (hl : l = (1+beta d)*v) :
    (actual d v Z C ξ).F = Rill.A l ξ := by
  change 1-(1+beta d)*v*Intrinsic.width d ξ*Z (Intrinsic.width d ξ) = _
  rw [mul_assoc _ (Intrinsic.width d ξ),h.first ξ hξ,← hl,Rill.A]

theorem ClockData.R_eq (v : ℝ) :
    Intrinsic.width d ξ*(actual d v Z C ξ).R = Chord.driftWidth d (time ξ) := by
  change Intrinsic.width d ξ*(Z (Intrinsic.width d ξ)-
    (1+beta d)*Intrinsic.width d ξ*C (Intrinsic.width d ξ)) = _
  linear_combination (h.first ξ hξ) - (h.second ξ hξ)

theorem ClockData.C_eq (hl : l = (1+beta d)*v) :
    (1+beta d)*Intrinsic.width d ξ^2*(actual d v Z C ξ).C =
      ξ-Rill.A l ξ*Chord.driftWidth d (time ξ) := by
  have hf := h.first ξ hξ
  have hr := h.R_eq hξ v
  change (1+beta d)*Intrinsic.width d ξ^2*
    (C (Intrinsic.width d ξ)+v*Z (Intrinsic.width d ξ)*(actual d v Z C ξ).R) = _
  rw [Rill.A,hl]
  linear_combination (h.second ξ hξ) +
    (1+beta d)*v*Intrinsic.width d ξ*(actual d v Z C ξ).R*hf + (1+beta d)*v*ξ*hr

theorem ClockData.A_eq (hl : l = (1+beta d)*v) :
    (1+beta d)*Intrinsic.width d ξ*(actual d v Z C ξ).A =
      ξ+beta d*Rill.A l ξ*Chord.driftWidth d (time ξ) := by
  change (1+beta d)*Intrinsic.width d ξ*(Z (Intrinsic.width d ξ)-
    beta d*Intrinsic.width d ξ*(actual d v Z C ξ).C) = _
  linear_combination (1+beta d)*(h.first ξ hξ) - beta d*(h.C_eq hξ hl)

#print axioms ClockData.A_eq

end Delta
end
end Landau.Sharp
