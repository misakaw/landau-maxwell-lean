module
public import Sharp.Turn29CenterPoint
public import Sharp.Turn29CenterEnd
public import Landau.Exterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Frame
variable {d : ℕ}
def arm (x v : Space d) (l a : Fin d) :=
  (if l=a then dot v x else 0)-x l*v a

theorem arm_dot (x v g : Space d) (l : Fin d) :
    dot (arm x v l) g = dot v x*g l-x l*dot v g := by
  simp only [dot,arm,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,mul_assoc,Finset.mul_sum]

theorem arm_normal (x v : Space d) (l : Fin d) : dot (arm x v l) x = 0 := by
  rw [arm_dot]
  ring

theorem arm_sq (x v : Space d) (l : Fin d) :
    dot (arm x v l) (arm x v l) =
      (dot v x)^2-(2*dot v x)*(v l*x l)+(dot v v)*(x l)^2 := by
  rw [arm_dot,dot_comm v (arm x v l),arm_dot]
  simp only [arm,ite_true]
  ring

theorem arm_sum (x v : Space d) :
    ∑ l, dot (arm x v l) (arm x v l) =
      ((d:ℝ)-2)*(dot v x)^2 + (dot v v)*dot x x := by
  simp only [arm_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [show (∑ l, v l*x l)=dot v x from rfl,
    show (∑ l, (x l)^2)=dot x x by simp only [sq,dot] ]
  ring

def rowH (f : Scalar d) (x : Space d) (l a : Fin d) := D a (D l f) x

theorem arm_trace (x v : Space d) (f : Scalar d) :
    ∑ l, dot (arm x v l) (rowH f x l) = dot v (axis f x) := by
  rw [show dot v (axis f x) = ∑ i, ∑ l, v i*rot i l (D l f) x by
    simp only [dot,axis,Finset.mul_sum],Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [arm_dot]
  simp only [dot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rowH rot
  ring

end Frame
end Turn
end Dual
end
end Landau.Sharp
