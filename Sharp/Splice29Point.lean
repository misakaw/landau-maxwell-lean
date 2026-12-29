module
public import Sharp.Splice29Leaf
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
variable {w z : Word} {d : Data} {x : State q} {a r : ℝ}

def rise (d : Data) (a : ℝ) (x : State q) (v : Draw q) (u : Fin q) : Word → ℝ
  | [] => 0
  | h::w => Leaf.value v 0 (gust d a x u) h * read v a x w +
      Leaf.value v a x h * rise d a x v u w

def push (d : Data) (a : ℝ) (x : State q) (v : Draw q) (u : Fin q) : Word → ℝ
  | [] => 0
  | h::w => Leaf.value v 0 (wind d x) h * read v a x w +
      Leaf.value v 0 (gust d a x u) h * rise d a x v u w +
      Leaf.value v a x h * push d a x v u w

variable (d : Data) (a : ℝ) (x : State q) (v : Draw q) (u : Fin q)
theorem leaf_exp (h : Leaf) :
    Expansion (fun t => Leaf.value v a (step d a x u t) h) (Leaf.value v a x h)
      (Leaf.value v 0 (gust d a x u) h) (Leaf.value v 0 (wind d x) h) := by
  cases h with
  | a => exact Expansion.const _
  | _ => exact Expansion.plain _ _ _

theorem word_exp (w : Word) :
    Expansion (fun t => read v a (step d a x u t) w) (read v a x w)
      (rise d a x v u w) (push d a x v u w) := by
  induction w with
  | nil => exact Expansion.const _
  | cons h w ih => exact (leaf_exp d a x v u h).mul ih

structure Diagram where
  count : ℕ
  word : Word
  deriving DecidableEq

namespace Diagram
def eval (m : Diagram) (a : ℝ) (x : State q) :=
  (q:ℝ)^m.count * (𝔼 v, read v a x m.word)

def gen (m : Diagram) (d : Data) (a : ℝ) (x : State q) :=
  (q:ℝ)^m.count * (𝔼 v, 𝔼 u, push d a x v u m.word)

theorem degree (m : Diagram) (a : ℝ) (hw : m.word.length ≤ 4) :
    Bounded (view (q:=q)) 4 (m.eval a) := by
  unfold eval
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact (((Bounded.sum (F:=fun (v : Draw q) (x : State q) => read v a x m.word)
    Finset.univ (fun v => read_degree v a m.word)).mono hw).scale _).scale _

theorem exact_gen (m : Diagram) (a : ℝ) (c : ℝ → Data) (r : ℝ) :
    Generates (Sill.system q a c) r (m.eval a) (m.gen (c r) a) := by
  let W : Draw q → ℝ := fun _ => (q:ℝ)^m.count * (Fintype.card (Draw q):ℝ)⁻¹
  have h (v : Draw q) :
      Generates (Sill.system q a c) r (fun y => read v a y m.word)
        (fun y => 𝔼 u, push (c r) a y v u m.word) := by
    intro y
    refine ⟨fun u => rise (c r) a y v u m.word,fun u => push (c r) a y v u m.word,
      fun u => word_exp _ _ _ _ u m.word,?_⟩
    simp only [Sill.system,Fintype.expect_eq_sum_div_card,div_eq_inv_mul,
      Fintype.card_fin,Finset.mul_sum]
  have hs := Generates.linear W h
  simp only [W,← Finset.mul_sum,mul_assoc] at hs
  change Generates _ _ (fun y => m.eval a y) (fun y => m.gen (c r) a y)
  simpa only [eval,gen,Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using hs

#print axioms exact_gen
end Diagram

end Splice
end
end Landau.Sharp
