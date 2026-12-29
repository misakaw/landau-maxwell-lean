module
public import Sharp.SplitHeat29RectangleWidth
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

open Chord

theorem information (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/3) :
    infoCold d t ≤ 1/scale t := by
  have hd' : 2 ≤ d := by omega
  have hq := order_pos hd'
  have hs := positive ht
  have hl := bandClock_pos_of_pos hd' (δ:=0) le_rfl zero_le_one ht
  have hu : 0 < bandClock d ((d:ℝ)/order d) t := Chord.upper_pos hd' ht
  have he : bandClock d ((d:ℝ)/order d) t = scale t+driftWidth d t/order d := by
    rw [band_expansion,show (d:ℝ) = order d+1 by simp [order] ]
    unfold driftWidth
    field_simp
    ring
  rw [infoCold_eq hd',div_le_div_iff₀ (mul_pos hl hu) hs,he,
    show bandClock d 0 t = scale t-driftWidth d t by simp [band_expansion,driftWidth] ]
  field_simp
  linarith only [main_width hd ht hy]

#print axioms information

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
