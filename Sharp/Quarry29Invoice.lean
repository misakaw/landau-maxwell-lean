module
public import Sharp.Splice29ODE
public import Sharp.Splice29Book
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry

open Splice (ID book)
open Sill (State)
open scoped Matrix BigOperators
variable {q : ℕ}

abbrev Index := Fin 13
abbrev Param := Index → ℝ

structure Part where
  axis : ID
  coeff : ℕ
  vars : List Index

def Part.fee (p : Param) (t : Part) := (t.coeff:ℝ)*(t.vars.map p).prod
def bill (p : Param) (z : ID → ℝ) (s : List Part) :=
  (s.map (fun t => t.fee p*z t.axis)).sum
def read (a : ℝ) (x : State q) (i : ID) := (book i).eval a x

theorem bill_append (p : Param) (z : ID → ℝ) (s t : List Part) :
    bill p z (s++t) = bill p z s+bill p z t := by
  simp only [bill,List.map_append,List.sum_append]

def pieces0 : List Part :=
  [⟨0,1,[0,0,4,4]⟩,⟨1,2,[0,0,4,5]⟩,⟨1,2,[0,1,4,4]⟩,
    ⟨2,2,[0,0,4,6]⟩,⟨3,1,[0,0,5,5]⟩,⟨3,1,[1,1,4,4]⟩,
    ⟨3,4,[0,1,4,5]⟩,⟨4,2,[0,0,5,6]⟩,⟨4,4,[0,1,4,6]⟩,
    ⟨5,1,[0,0,6,6]⟩,⟨6,2,[0,1,5,5]⟩,⟨6,2,[1,1,4,5]⟩,
    ⟨7,2,[1,1,4,6]⟩,⟨7,4,[0,1,5,6]⟩,⟨8,2,[0,1,6,6]⟩,
    ⟨9,1,[1,1,5,5]⟩,⟨10,2,[1,1,5,6]⟩,⟨11,1,[1,1,6,6]⟩]

def pieces1 : List Part :=
  [⟨12,4,[0,2,4,7]⟩,⟨13,4,[0,2,4,8]⟩,⟨14,4,[0,2,5,7]⟩,
    ⟨14,4,[1,2,4,7]⟩,⟨15,4,[0,2,5,8]⟩,⟨15,4,[1,2,4,8]⟩,
    ⟨16,4,[0,2,6,7]⟩,⟨17,4,[0,2,6,8]⟩,⟨18,4,[1,2,5,7]⟩,
    ⟨19,4,[1,2,5,8]⟩,⟨20,4,[1,2,6,7]⟩,⟨21,4,[1,2,6,8]⟩]

def pieces2 : List Part :=
  [⟨22,2,[2,2,7,7]⟩,⟨23,4,[2,2,7,8]⟩,⟨24,2,[2,2,8,8]⟩]

def pieces3 : List Part :=
  [⟨12,2,[0,7,7]⟩,⟨13,4,[0,7,8]⟩,⟨14,2,[1,7,7]⟩,
    ⟨15,4,[1,7,8]⟩,⟨25,2,[0,3,7,7]⟩,⟨26,4,[0,3,7,8]⟩,
    ⟨27,2,[0,8,8]⟩,⟨28,2,[0,3,8,8]⟩,⟨29,2,[1,3,7,7]⟩,
    ⟨30,4,[1,3,7,8]⟩,⟨31,2,[1,8,8]⟩,⟨32,2,[1,3,8,8]⟩]

def pieces4 : List Part :=
  [⟨25,2,[2,2,4,9]⟩,⟨29,2,[2,2,5,9]⟩,⟨33,2,[2,2,4,10]⟩,
    ⟨34,2,[2,2,5,10]⟩,⟨35,2,[2,2,6,9]⟩,⟨36,2,[2,2,6,10]⟩]

def pieces5 : List Part :=
  [⟨25,4,[2,7,9]⟩,⟨26,4,[2,8,9]⟩,⟨33,4,[2,7,10]⟩,
    ⟨37,4,[2,3,7,9]⟩,⟨38,4,[2,3,7,10]⟩,⟨39,4,[2,3,8,9]⟩,
    ⟨40,4,[2,8,10]⟩,⟨41,4,[2,3,8,10]⟩]

def pieces6 : List Part :=
  [⟨42,1,[9,9]⟩,⟨43,2,[9,10]⟩,⟨44,2,[3,9,9]⟩,
    ⟨45,4,[3,9,10]⟩,⟨46,1,[10,10]⟩,⟨47,2,[3,10,10]⟩,
    ⟨48,1,[3,3,9,9]⟩,⟨49,2,[3,3,9,10]⟩,⟨50,1,[3,3,10,10]⟩]

def meanParts : List Part :=
  [⟨51,1,[0,11,11]⟩,⟨52,2,[0,11,12]⟩,⟨53,1,[0,12,12]⟩,
    ⟨54,1,[1,11,11]⟩,⟨55,2,[1,11,12]⟩,⟨56,1,[1,12,12]⟩,
    ⟨57,2,[2,11,11]⟩,⟨58,2,[2,11,12]⟩,⟨59,1,[11,11]⟩,
    ⟨60,1,[3,11,11]⟩]

def covParts := pieces0++pieces1++pieces2++pieces3++pieces4++pieces5++pieces6

theorem average_bill {ι : Type} [Fintype ι] (P : ι → State q) (W : ℝ → ι → ℝ)
    (p : Param) (a : ℝ) (s : List Part) :
    LatticeFlow.avg P W 1 (fun x => bill p (read a x) s) =
      bill p (Splice.moments P W a book 1) s := by
  induction s with
  | nil => simp [bill,LatticeFlow.avg]
  | cons t s ih =>
    simp only [bill,List.map_cons,List.sum_cons,LatticeFlow.avg,mul_add,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih,Splice.moments,LatticeFlow.avg,Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

#print axioms average_bill

end Quarry
end
end Landau.Sharp
