module
public import Sharp.SplitHeat29RectangleArea
public import Sharp.SplitHeat29RectangleLimit
public import Sharp.SplitHeat29RectangleCost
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

theorem terminal (hd : 4 ≤ d) (ht : 0 < T) (hy : scale T ≤ 1/3) :
    BeamModel.principal d T (Orbit.clock.u T) + allowance d T T + scale T / 25 ≤
      (d:ℝ)+1 := by
  obtain ⟨p,v⟩ := state hd (t:=T) ⟨ht,le_rfl⟩ hy
  rw [v.principal_eq,end_allowance v,v.current,v.d_eq]
  exact Box.terminal v.good

theorem sufficient (hd : 4 ≤ d) (ht : 0 < T) (hy : scale T ≤ 1/3) :
    BeamModel.Trial d (shift T) T (wh T) (wc T) (allowance d T) := by
  have hd' : 2 ≤ d := by omega
  have hm := matches_eq T
  have hs := positive ht
  have hu := remaining T
  refine ⟨rfl,by simp [shift,scale],by simp [shift,scale],
    fun t _ => shift_speed T t,fun t _ => shift_diag T t,
    upper_limit hd' T,lower_limit hd' T,
    ⟨by unfold wh;positivity,by unfold wc;positivity⟩,hm.1,hm.2,(origin d T).ge,
    fun t _ => (total_deriv d ht t).continuousAt.continuousWithinAt,?_,?_⟩
  · intro t h
    obtain ⟨p,v⟩ := state hd h hy
    refine ⟨_,state_deriv v,?_⟩
    obtain ⟨ha,hb,hc,he⟩ := represent v
    rw [expense,v.prices.1,v.prices.2,ha,hb,hc,he]
    exact v.net_le v.back_range
  linarith only [terminal hd ht hy,hs]

#print axioms terminal
#print axioms sufficient

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
