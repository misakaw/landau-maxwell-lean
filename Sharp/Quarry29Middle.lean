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

theorem part3 [NeZero q] (a : ℝ) :
    2 * pk p x * (pw p x ⬝ᵥ pa p x *ᵥ pw p x) =
      bill p (read a x) pieces3 := by
  simp only [bill,read,Part.fee,pieces3,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pk,pw,pa,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,
    Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,swap_c,dotProduct_comm x.U x.R,cell12,cell13,cell14,cell15,
    cell25,cell26,cell27,cell28,cell29,cell30,cell31,cell32]
  push_cast
  ring

theorem part4 [NeZero q] (a : ℝ) :
    2 * pg p x * (pv p x ⬝ᵥ pt p x *ᵥ pv p x) =
      bill p (read a x) pieces4 := by
  simp only [bill,read,Part.fee,pieces4,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pg,pv,pt,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul,cell25,cell29,cell33,cell34,
    cell35,cell36]
  push_cast
  ring

theorem part5 [NeZero q] (a : ℝ) :
    4 * (pv p x ⬝ᵥ (pt p x * pa p x) *ᵥ pw p x) =
      bill p (read a x) pieces5 := by
  simp only [bill,read,Part.fee,pieces5,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil]
  simp only [pv,pt,pa,pw,mul_add,mul_one,add_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
    smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,swap_cd,cell25,
    cell26,cell33,cell37,cell38,cell39,cell40,cell41]
  push_cast
  ring

#print axioms part5

end Quarry
end
end Landau.Sharp
