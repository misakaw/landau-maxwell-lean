module
public import Sharp.Splice29Factor
public import Sharp.Splice29Marked
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

open Sill (State Data Coord view step drive drift gap slope diag edge gust wind)
open LatticeFlow (Bounded Coeff Motion Expansion Generates)
open scoped BigOperators
variable {q : ℕ}
def forGap (r : ℕ) (i j z : Slot) : Terms :=
  [⟨1,0,r,[.H],[(i,j)],[]⟩,
   ⟨-1,1,r,[.L],[(i,j)],[.C z z]⟩]

def forSlope (r : ℕ) (i j z : Slot) : Terms :=
  [⟨1,0,r,[.H₁],[(i,j)],[]⟩,
   ⟨-1,1,r,[.L₁],[(i,j)],[.C z z]⟩,
   ⟨-1,1,r,[.L],[(i,j)],[.D z z]⟩]

def force (z : Slot) : Leaf → Terms
  | .a => []
  | .F => [⟨1,0,0,[.B],[],[.G 4]⟩]
  | .H => [⟨1,0,0,[.B₁],[],[.G 4]⟩,⟨1,0,0,[.B],[],[.J 4]⟩]
  | .G i => [⟨-1,0,0,[],[(i,4)],[.a]⟩,⟨-1,0,0,[.S],[(i,4)],[.F]⟩]
  | .J i => [⟨-1,0,0,[],[(i,4)],[.F]⟩,⟨-1,0,0,[.S],[(i,4)],[.H]⟩]
  | .R i => forGap 0 i 4 z ++ [⟨-1,0,0,[.L],[],[.C i 4]⟩]
  | .U i => forSlope 0 i 4 z ++
      [⟨-1,0,0,[.L₁],[],[.C i 4]⟩,⟨-1,0,0,[.L],[],[.D i 4]⟩]
  | .C i j => [⟨1,0,0,[],[(i,4)],[.R j]⟩,⟨1,0,0,[],[(j,4)],[.R i]⟩]
  | .D i j => [⟨1,0,0,[],[(i,4)],[.U j]⟩,⟨1,0,0,[],[(j,4)],[.U i]⟩]

def bend (z : Slot) : Leaf → Terms
  | .R i => [⟨-1,0,1,[.L],[],[.R i]⟩]
  | .U i => [⟨-1,0,1,[.L],[],[.U i]⟩,⟨-1,0,1,[.L₁],[],[.R i]⟩]
  | .C i j => forGap 1 i j z
  | .D i j => forSlope 1 i j z
  | _ => []

def once : Word → Terms
  | [] => []
  | h::w => cross (force 6 h) (whole w) ++ cross (whole [h]) (once w)

def twiceAt : Word → Terms
  | [] => []
  | h::w => cross (bend 5 h) (whole w) ++ cross (force 5 h) (once w) ++
      cross (whole [h]) (twiceAt w)

variable (v : Draw q) (d : Data) (a : ℝ) (x : State q) (z : Slot)

theorem force_val (p : Leaf) :
    total v d a x (force z p) =
      Leaf.value v 0 (gust (marked d x (v z)) a x (v 4)) p := by
  cases p <;>
    simp only [force,forGap,forSlope,total,Factor.val,Factor.coeff,
      Leaf.value,read,gates,List.map_append,List.sum_append,
      List.map_nil,List.map_cons,List.prod_nil,List.prod_cons,List.sum_nil,List.sum_cons,
      letter,gust,edge,gap_mark,slope_mark] <;>
    simp [marked] <;> ring

theorem bend_val (p : Leaf) :
    total v d a x (bend z p) =
      Leaf.value v 0 (wind (marked d x (v z)) x) p := by
  cases p <;>
    simp only [bend,forGap,forSlope,total,Factor.val,Factor.coeff,
      read,gates,List.map_nil,List.map_cons,List.prod_nil,List.prod_cons,List.sum_nil,
      List.sum_cons,Leaf.value,letter,wind,gap_mark,slope_mark] <;>
    simp [marked] <;> ring

#print axioms force_val
#print axioms bend_val

end Splice
end
end Landau.Sharp
