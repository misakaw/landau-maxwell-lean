module
public import Sharp.SplitHeat29RectangleShift
public import Sharp.Pack29WingEval
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
open Rectangle

def area (x y j w : ℝ) :=
  b0 y j w*x^1/1+
    b1 y j w*x^2/2+
    b2 y j w*x^3/3+
    b3 y j w*x^4/4+
    b4 y j w*x^5/5+
    b5 y j w*x^6/6

theorem origin (y j w : ℝ) : area 0 y j w = 0 := by simp [area]

theorem total (y j w : ℝ) :
    area 1 y j w = Digits.Vector.CoreWing.mean y j w := by
  simp [area,Digits.Vector.CoreWing.mean]

theorem area_deriv (x y j w : ℝ) : HasDerivAt (fun z => area z y j w)
    (charge x y j w) x := by
  have h := hasDerivAt_id' x
  apply ((((((((h.pow 1).const_mul (b0 y j w)).div_const 1).add
    (((h.pow 2).const_mul (b1 y j w)).div_const 2)).add
    (((h.pow 3).const_mul (b2 y j w)).div_const 3)).add
    (((h.pow 4).const_mul (b3 y j w)).div_const 4)).add
    (((h.pow 5).const_mul (b4 y j w)).div_const 5)).add
    (((h.pow 6).const_mul (b5 y j w)).div_const 6)).congr_deriv
  unfold charge
  norm_num
  ring

#print axioms area_deriv

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
