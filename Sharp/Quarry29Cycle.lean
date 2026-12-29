module
public import Sharp.Quarry29Tile
public import Sharp.Quarry29Paths
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry

open Sill (State)
open Matrix (trace)
open scoped Matrix BigOperators
variable {q : ℕ} (p : Param) (x : State q)

theorem part6 [NeZero q] (a : ℝ) :
    trace (pt p x * pa p x * (pt p x * pa p x)) =
      bill p (read a x) pieces6 := by
  simp only [bill,read,Part.fee,pieces6,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pt,pa,mul_add,mul_one,add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc,cell42,cell43,cell44,
    cell45,cell46,cell47,cell48,cell49,cell50]
  simp only [Matrix.trace_mul_comm (MD x) (MC x),rotate (MD x) (MC x) (MC x),rotate (MC x) (MD x) (MC x),
    rotate (MD x) (MD x) (MC x),rotate (MD x) (MC x) (MD x),
    rotate4 (MD x) (MC x) (MC x) (MC x),rotate4 (MC x) (MD x) (MC x) (MC x),
    rotate4 (MC x) (MC x) (MD x) (MC x),rotate4 (MD x) (MC x) (MD x) (MC x)]
  push_cast
  ring

#print axioms part6

end Quarry
end
end Landau.Sharp
