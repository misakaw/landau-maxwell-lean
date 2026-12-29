module
public import Sharp.Coupon28Rate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Dynamics Landau.Angular
open MeasureTheory
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual
namespace Turn
namespace Frame

variable {d : ℕ}

def axis (f : Scalar d) (x : Space d) (i : Fin d) :=
  ∑ j, rot i j (D j f) x

def area (f : Scalar d) (x : Space d) :=
  ∑ i, half (fun a b => (rot a b (D i f) x)^2)

def factor (z x : Space d) (i j : Fin d) :=
  (z i)^2 + (z j)^2 + (order d - 1) *
    (z i * x j - z j * x i)^2 / (∑ l, (x l)^2)

end Frame
end Turn
end Dual
end
end Landau.Sharp
