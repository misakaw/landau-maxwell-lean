module
public import Sharp.Splice29Labels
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
inductive Leaf where
  | a
  | F
  | H
  | G (i : Slot)
  | J (i : Slot)
  | R (i : Slot)
  | U (i : Slot)
  | C (i j : Slot)
  | D (i j : Slot)
  deriving DecidableEq

namespace Leaf
def value (v : Draw q) (a : ℝ) (x : State q) : Leaf → ℝ
  | .a => a
  | .F => x.F
  | .H => x.H
  | .G i => x.G (v i)
  | .J i => x.J (v i)
  | .R i => x.R (v i)
  | .U i => x.U (v i)
  | .C i j => x.C (v i) (v j)
  | .D i j => x.D (v i) (v j)

def reindex (p : Slot → Slot) : Leaf → Leaf
  | .a => .a
  | .F => .F
  | .H => .H
  | .G i => .G (p i)
  | .J i => .J (p i)
  | .R i => .R (p i)
  | .U i => .U (p i)
  | .C i j => .C (p i) (p j)
  | .D i j => .D (p i) (p j)

def orient : Leaf → Leaf
  | .C i j => if i≤j then .C i j else .C j i
  | .D i j => if i≤j then .D i j else .D j i
  | u => u

theorem degree (v : Draw q) (a : ℝ) (u : Leaf) :
    Bounded view 1 (fun x => value v a x u) := by
  cases u with
  | a => exact Bounded.const _ _ _
  | F => exact Bounded.letter_mem view .F
  | H => exact Bounded.letter_mem view .H
  | G i => exact Bounded.letter_mem view (.G (v i))
  | J i => exact Bounded.letter_mem view (.J (v i))
  | R i => exact Bounded.letter_mem view (.R (v i))
  | U i => exact Bounded.letter_mem view (.U (v i))
  | C i j => exact Bounded.letter_mem view (.C (v i) (v j))
  | D i j => exact Bounded.letter_mem view (.D (v i) (v j))

theorem reindex_value (v : Draw q) (a : ℝ) (x : State q) (p : Slot → Slot) (u : Leaf) :
    value v a x (reindex p u) = value (v ∘ p) a x u := by cases u <;> rfl

theorem orient_value (v : Draw q) (a : ℝ) (x : State q) (u : Leaf) :
    value v a x (orient u) = value v a x u := by
  cases u <;> try rfl
  all_goals simp only [orient]; split
  · rfl
  · exact x.cSymm _ _
  · rfl
  · exact x.dSymm _ _

end Leaf

abbrev Word := List Leaf
def read (v : Draw q) (a : ℝ) (x : State q) (w : Word) : ℝ :=
  (w.map (Leaf.value v a x)).prod

variable (v : Draw q) (a : ℝ) (x : State q)
theorem nil_read : read v a x [] = 1 := rfl

theorem cons_read (u : Leaf) (w : Word) :
    read v a x (u::w) = Leaf.value v a x u*read v a x w := rfl

theorem append_read (w z : Word) :
    read v a x (w++z) = read v a x w*read v a x z := by
  simp only [read,List.map_append,List.prod_append]

theorem map_read (p : Slot → Slot) (w : Word) :
    read v a x (w.map (Leaf.reindex p)) = read (v ∘ p) a x w := by
  simp only [read,List.map_map,Function.comp_def,Leaf.reindex_value]

theorem orient_read (w : Word) : read v a x (w.map Leaf.orient) = read v a x w := by
  simp only [read,List.map_map,Function.comp_def,Leaf.orient_value]

theorem read_degree (w : Word) :
    Bounded view w.length (fun y => read v a y w) := by
  induction w with
  | nil => exact Bounded.const _ _ 1
  | cons u w ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (Leaf.degree v a u).mul ih

#print axioms read_degree

end Splice
end
end Landau.Sharp
