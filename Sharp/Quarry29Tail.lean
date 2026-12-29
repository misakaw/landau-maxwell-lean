module
public import Sharp.Quarry29Tile
public import Sharp.Quarry29Means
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

theorem part7 [NeZero q] (a : ℝ) :
    pk p x * pz p x * pz p x + 2 * pz p x * (pv p x ⬝ᵥ pj p x) + pj p x ⬝ᵥ pa p x *ᵥ pj p x =
      bill p (read a x) meanParts := by
  simp only [bill,read,Part.fee,meanParts,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pk,pz,pv,pj,pa,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,
    Matrix.one_mulVec,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm x.R x.J,cell51,cell52,cell53,cell54,cell55,cell56,cell57,
    cell58,cell59,cell60]
  push_cast
  ring

#print axioms part7

end Quarry
end
end Landau.Sharp
