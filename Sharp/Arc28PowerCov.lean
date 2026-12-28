module
public import Sharp.Arc28ComponentLow
public import Sharp.Arc28ComponentHigh
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open PlaneHeat

def covPower (q y : ℝ) :=
  quartic (amp (loss q) y) (component0 q) (component1 q)
    (component2 q) (component3 q) (component4 q)

theorem covPower_id (q y : ℝ) : covForm q y (solution q) = covPower q y := by
  rw [cov_split]
  simp only [covPower,split0_id,split1_id,split2_id,split3_id,split4_id]

#print axioms covPower_id

end Arc

end
end Landau.Sharp
