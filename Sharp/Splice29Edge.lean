module
public import Sharp.Splice29Factor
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
structure Ticket (ι : Type) where
  dst : ι
  power : ℕ
  swaps : List Link
  deriving DecidableEq

structure Edge (ι : Type) where
  dst : ι
  sign : ℤ
  power : ℕ
  symbols : List Letter
  deriving DecidableEq

variable {ι : Type}
namespace Edge
def val (q : ℕ) (d : Data) (e : Edge ι) :=
  (e.sign:ℝ)*(q:ℝ)⁻¹^e.power*(e.symbols.map (letter d)).prod
end Edge

def edges : Terms → List (Ticket ι) → List (Edge ι)
  | t::s,r::z => ⟨r.dst,t.sign,r.power,t.letters⟩ :: edges s z
  | _,_ => []

def applyRow (q : ℕ) (d : Data) (x : ι → ℝ) (w : List (Edge ι)) :=
  (w.map (fun e => e.val q d*x e.dst)).sum

theorem cons_row (q : ℕ) (d : Data) (x : ι → ℝ) (t : Edge ι) (z : List (Edge ι)) :
    applyRow q d x (t::z) = t.val q d*x t.dst + applyRow q d x z := rfl

theorem add_row (q : ℕ) (d : Data) (x y : ι → ℝ) (z : List (Edge ι)) :
    applyRow q d (x+y) z = applyRow q d x z+applyRow q d y z := by
  induction z with
  | nil => simp [applyRow]
  | cons t z ih => rw [cons_row,cons_row,cons_row,ih,Pi.add_apply]; ring

theorem scale_row (q : ℕ) (d : Data) (x : ι → ℝ) (z : List (Edge ι)) (c : ℝ) :
    applyRow q d (c • x) z = c*applyRow q d x z := by
  induction z with
  | nil => simp [applyRow]
  | cons t z ih => rw [cons_row,cons_row,ih,Pi.smul_apply,smul_eq_mul]; ring

#print axioms add_row

end Splice
end
end Landau.Sharp
