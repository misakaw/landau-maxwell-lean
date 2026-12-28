module
public import Sharp.PlaneLate28
public import Sharp.PlaneMix28Application
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PlaneMix

theorem forward_of_late : Forward := by
  intro ξ hn b hb hstart
  exact PlaneLate.continue_from hn cutoff_pos hb
    (by rw [scale_cutoff])
    hstart

#print axioms forward_of_late

end PlaneMix

end
end Landau.Sharp
