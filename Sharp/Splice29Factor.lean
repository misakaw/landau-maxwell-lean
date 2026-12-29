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
inductive Letter where
  | S | B | B₁ | L | L₁ | H | H₁
  deriving DecidableEq

def letter (d : Data) : Letter → ℝ
  | .S => d.S
  | .B => d.B
  | .B₁ => d.B₁
  | .L => d.L
  | .L₁ => d.L₁
  | .H => d.H
  | .H₁ => d.H₁

abbrev Link := Slot × Slot

def gates (v : Draw q) (s : List Link) :=
  (s.map (fun i => diag (v i.1) (v i.2))).prod

theorem gates_cons (v : Draw q) (i j : Slot) (s : List Link) :
    gates v ((i,j)::s) = diag (v i) (v j)*gates v s := rfl
theorem gates_append (v : Draw q) (s t : List Link) :
    gates v (s++t) = gates v s * gates v t := by
  simp only [gates,List.map_append,List.prod_append]

/-- A single summand of a product rule. The powers are left
unsigned until the Kronecker deltas have been eliminated. -/
structure Factor where
  sign : ℤ
  dim : ℕ
  inv : ℕ
  letters : List Letter
  links : List Link
  word : Word
  deriving DecidableEq

namespace Factor
def coeff (q : ℕ) (d : Data) (t : Factor) :=
  (t.sign:ℝ)*(q:ℝ)^t.dim*(q:ℝ)⁻¹^t.inv*(t.letters.map (letter d)).prod

def val (v : Draw q) (d : Data) (a : ℝ) (x : State q) (t : Factor) :=
  t.coeff q d * (gates v t.links*read v a x t.word)

def times (t u : Factor) : Factor :=
  ⟨t.sign*u.sign,t.dim+u.dim,t.inv+u.inv,t.letters++u.letters,t.links++u.links,
    t.word++u.word⟩

theorem times_val (v : Draw q) (d : Data) (a : ℝ) (x : State q) (t u : Factor) :
    val v d a x (times t u) = val v d a x t * val v d a x u := by
  simp only [times,val,coeff,gates_append,append_read,Int.cast_mul,pow_add,
    List.map_append,List.prod_append]
  ring

end Factor

abbrev Terms := List Factor
def total (v : Draw q) (d : Data) (a : ℝ) (x : State q) (z : Terms) :=
  (z.map (Factor.val v d a x)).sum

def cross (z b : Terms) : Terms :=
  z.flatMap fun t => b.map (Factor.times t)

def whole (w : Word) : Terms := [⟨1,0,0,[],[],w⟩]
variable (v : Draw q) (d : Data) (a : ℝ) (x : State q)
theorem cons_total (t : Factor) (z : Terms) :
    total v d a x (t::z) = Factor.val v d a x t+total v d a x z := rfl

theorem append_total (z b : Terms) :
    total v d a x (z++b) = total v d a x z+total v d a x b := by
  simp only [total,List.map_append,List.sum_append]

theorem whole_total (w : Word) :
    total v d a x (whole w) = read v a x w := by
  simp [total,Factor.val,Factor.coeff,whole,gates]

theorem cross_total (z b : Terms) :
    total v d a x (cross z b) = total v d a x z*total v d a x b := by
  have h (t : Factor) (m : Terms) :
      total v d a x (m.map (Factor.times t)) =
        Factor.val v d a x t*total v d a x m := by
    induction m with
    | nil => simp [total]
    | cons u m ih =>
      rw [List.map_cons,cons_total,cons_total,Factor.times_val,ih,mul_add]
  induction z with
  | nil => simp [total,cross]
  | cons t z ih =>
    rw [show cross (t::z) b = b.map (Factor.times t)++cross z b from rfl,
      append_total,cons_total,h,ih,add_mul]

#print axioms cross_total

end Splice
end
end Landau.Sharp
