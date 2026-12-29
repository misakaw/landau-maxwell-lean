module
public import Sharp.Quarry29Tile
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

theorem part0 [NeZero q] (a : ℝ) :
    pk p x * pk p x * pg p x * pg p x =
      bill p (read a x) pieces0 := by
  simp only [bill,read,Part.fee,pieces0,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pk,pg,cell0,cell1,cell2,cell3,cell4,cell5,cell6,cell7,cell8,cell9,cell10,
    cell11]
  push_cast
  ring

theorem part1 [NeZero q] (a : ℝ) :
    4 * pk p x * pg p x * (pv p x ⬝ᵥ pw p x) =
      bill p (read a x) pieces1 := by
  simp only [bill,read,Part.fee,pieces1,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pk,pg,pv,pw,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    cell12,cell13,cell14,cell15,cell16,cell17,cell18,cell19,cell20,cell21]
  push_cast
  ring

theorem part2 [NeZero q] (a : ℝ) :
    2 * (pv p x ⬝ᵥ pw p x) * (pv p x ⬝ᵥ pw p x) =
      bill p (read a x) pieces2 := by
  simp only [bill,read,Part.fee,pieces2,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pv,pw,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,cell22,
    cell23,cell24]
  push_cast
  ring

#print axioms part2

end Quarry
end
end Landau.Sharp
