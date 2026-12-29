module
public import Sharp.Turn29FrameVectorArm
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
theorem cs_contract (A B : Fin d → Arr d) :
    (∑ l, contract (A l) (B l))^2 ≤
      (∑ l, contract (A l) (A l))*(∑ l, contract (B l) (B l)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin d × Fin d × Fin d))
    (fun p => A p.1 p.2.1 p.2.2)
    (fun p => B p.1 p.2.1 p.2.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [contract,half,← Finset.sum_div,← sq]
  linarith only [h]

theorem arm_pair (x v : Space d) (F : Fin d → Space d) :
    ∑ l, contract (wedge x (arm x v l)) (wedge x (F l)) =
      dot x x * (∑ l, dot (arm x v l) (F l)) := by
  simp only [contract_wedge,arm_normal,mul_zero,sub_zero,Finset.mul_sum]

theorem arm_bound (x v : Space d) (f : Scalar d) :
    (dot x x * dot v (axis f x))^2 ≤
      dot x x * (((d:ℝ)-2)*(dot v x)^2 + dot v v*dot x x)*area f x := by
  have h := cs_contract (fun l => wedge x (arm x v l)) (fun l => wedge x (rowH f x l))
  rw [arm_pair,arm_trace,arm_pair,arm_sum] at h
  have he : (∑ l, contract (wedge x (rowH f x l)) (wedge x (rowH f x l))) = area f x := by
    simp only [contract,wedge,rowH,area,rot,sq]
  rw [he] at h
  exact h

#print axioms arm_bound

end Frame
end Turn
end Dual
end
end Landau.Sharp
