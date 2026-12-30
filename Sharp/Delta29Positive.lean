module
public import Sharp.Delta29Rat
public import Sharp.Vista29Widths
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

open Rill (frame Y G R)
variable (h : ClockData d Z C) (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1)
  (hl : l = (1+beta d)*v)

include h hd hξ hl

theorem ClockData.C_pos (hs : ξ ≤ 1/10) (ha : l ∈ Ioc (0:ℝ) 1) :
    0 < (actual d v Z C ξ).C := by
  have hj := (Rectangle.small hd).1
  have hh : Chord.driftWidth d (time ξ) ≤ ξ := by
    have hh := (Vista.width_caps hd (Arch.time_pos hξ)
      (by rw [Arch.scale_time hξ.2]; exact hs) (le_refl 0)).1.2
    rwa [Arch.scale_time hξ.2] at hh
  have ht : Rill.A l ξ ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hξ.1.le ha.2).trans hξ.2.le),
      sub_lt_self _ (mul_pos ha.1 hξ.1)⟩
  have hv := (mul_le_mul_of_nonneg_left hh ht.1).trans_lt (mul_lt_of_lt_one_left hξ.1 ht.2)
  have hp := sub_pos.mpr hv
  rw [← h.C_eq hξ hl] at hp
  exact pos_of_mul_pos_right hp (by positivity)

#print axioms ClockData.C_pos

end Delta
end
end Landau.Sharp
