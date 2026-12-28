module
public import Sharp.AxisBudget28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false

namespace Speed

def rationalK (r : ℝ) := (20*r+9)/(3*(10*r^2+12*r+3))

#print axioms rationalK

end Speed
end
end Landau.Sharp
