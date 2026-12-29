module
public import Sharp.SplitHeat29RectangleAxes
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

theorem up :
    BeamModel.U d t (Orbit.clock.u t) (Orbit.clock.c t) p.da p.aC = p.up := by
  have hx : 0 < Orbit.clock.u t := (Orbit.clock_valid T).positive _ v.time
  have he : 0 < E d t := Line.gap_pos v.two v.time.1
  have hh : (Orbit.clock.u t*g d t+p.aC)/E d t = p.side := v.side_shift
  apply mul_left_cancel₀ (show 2*E d t ≠ 0 by positivity)
  rw [U_eq v.two v.time.1,axialN,Box.up,← hh,← v.e,← v.clock_c]
  field_simp
  ring

theorem side_rate (ha : 0 ≤ a) :
    BeamModel.V d t (Orbit.clock.u t) (Orbit.clock.c t) (p.high a) (p.low a)
      p.aH p.aC p.db = p.incidence a := by
  have hx : 0 < Orbit.clock.u t := (Orbit.clock_valid T).positive _ v.time
  have hm := M_pos v.two t
  apply mul_left_cancel₀ (show 2*BeamModel.M d t ≠ 0 by positivity)
  rw [V_eq v.two,sideN,v.m,Box.identity v.good ha,v.g_eq,← v.clock_c,← v.clock_u]
  have hj : 1/order d = p.j := v.rank
  rw [hj,show -2*(2*p.n*p.R)/order d = -2*(2*p.n*p.R)*p.j by rw [← hj];ring]
  rw [mul_add (Orbit.clock.u t),mul_div_cancel₀ _ hx.ne']
  ring

#print axioms up
#print axioms side_rate
end State

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
