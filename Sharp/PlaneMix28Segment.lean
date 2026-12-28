module
public import Sharp.PlaneMix28Application
public import Sharp.ClockConvex28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneMix

open Landau.Velocity.Atom

theorem convex_segment : ConvexComparison := by
  intro t ht ρ hs i j hi b
  obtain ⟨hl,hu⟩ := full_range hs j
  exact clockResidual_mix (a:=diffusivity ρ j/2) le_rfl hs
    (Beams.standard j) (Beams.standard i) ht j b (weights hs hi)
    (by linarith) (by linarith)

#print axioms convex_segment

end PlaneMix

end
end Landau.Sharp
