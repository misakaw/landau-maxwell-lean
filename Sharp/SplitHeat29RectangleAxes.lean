module
public import Sharp.SplitHeat29RectangleState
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

theorem top (b : ℝ) :
    Line.top d t (Orbit.clock.u t) b = p.axial+b/(p.s^2*p.K) := by
  have h : Small.axisVar d t = p.s^2*p.K := by
    rw [Small.axisVar,v.d_eq,v.q,v.temp,v.unit]
    exact Box.variance v.good
  rw [Line.top_expand v.two,h,Small.axisGap,v.clock_u,v.d_eq,v.temp,v.unit]
  exact Box.primary v.good b

theorem low (b : ℝ) :
    Line.low d t (Orbit.clock.u t) b = p.trans+b/(p.s*p.D) := by
  rw [Line.low]
  change (Orbit.clock.u t*g d t+b)/E d t=_
  rw [v.e,v.g_eq,v.clock_u]
  exact Box.secondary v.good b

theorem base : 1/order d*Line.base d t = p.n*p.u^2 := by
  change beta d*Line.base d t=_
  rw [Line.base,massB,unit_eq,v.unit,← order_eq,v.d_eq,v.rank]
  have hj := v.good.j.1
  unfold Box.n
  field_simp
  ring

theorem principal_eq :
    principal d t (Orbit.clock.u t) = 2*(p.axial+(1/p.j)*p.trans) := by
  rw [BeamModel.principal,v.top,v.low,v.q,zero_div,zero_div,add_zero,add_zero]

theorem top_shift : Line.top d t (Orbit.clock.u t) p.aH = p.top := by
  rw [v.top]
  exact Box.top_eq v.good

theorem side_shift : Line.low d t (Orbit.clock.u t) p.aC = p.side := by
  rw [v.low]
  exact Box.side_eq v.good

#print axioms principal_eq
#print axioms base
end State

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
