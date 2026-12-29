module
public import Sharp.SplitHeat29RectangleControls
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

variable {p : Box}

namespace State
variable (v : State d T t p)
include v

theorem hot_cost :
    BeamModel.hot (E d t) (Orbit.clock.c t) (Line.top d t (Orbit.clock.u t) p.aH)
      (Line.low d t (Orbit.clock.u t) p.aC)
      (BeamModel.U d t (Orbit.clock.u t) (Orbit.clock.c t) p.da p.aC) p.aH p.aC
        (infoCold d t) ≤ p.hot := by
  have h := information v.dim v.time.1 (v.current.trans_le v.good.s_le)
  rw [v.current] at h
  rw [v.top_shift,v.side_shift,v.up,v.e,v.clock_c]
  exact Box.hot_le v.good h

theorem cold_cost (ha : 0 ≤ a) :
    BeamModel.cold (1/order d) (Line.cap d t) (Line.base d t) (BeamModel.M d t)
      (Orbit.clock.c t) (Orbit.clock.u t)
      (Line.top d t (Orbit.clock.u t) p.aH) (Line.low d t (Orbit.clock.u t) p.aC)
      (BeamModel.V d t (Orbit.clock.u t) (Orbit.clock.c t)
        (p.high a) (p.low a) p.aH p.aC p.db) = p.cold a := by
  rw [v.top_shift,v.side_shift,v.side_rate ha,v.cap,v.m,v.clock_c,v.clock_u]
  unfold BeamModel.cold
  rw [mul_assoc 2 (1/order d) (Line.base d t),v.base,show 1/order d = p.j from v.rank]
  exact Box.cold_eq v.good ha

theorem net_le (ha : a ∈ Icc 0 p.H) :
    net d t (Orbit.clock.u t) (Orbit.clock.c t) (p.high a) (p.low a)
      p.aH p.aC p.da p.db ≤ p.pay := by
  have h : 0 ≤ p.high a :=
    div_nonneg (mul_pos v.good.U_pos (v.good.r_pos ha.2)).le
      (by have := v.good.y.1;positivity)
  rw [net,v.cold_cost ha.1,v.q]
  exact (add_le_add (mul_le_mul_of_nonneg_left v.hot_cost h) le_rfl).trans
    (Box.paid v.good ha)

#print axioms net_le
end State

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
