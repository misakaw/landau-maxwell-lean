module
public import Sharp.Splice29System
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

open LatticeFlow (avg Law poly)
variable {ι κ : Type} {B : ι → Diagram}


/-- Cold data have zero initial hot amplitude. Keep the 19 mean
coordinates that are needed for their contribution to the price. -/
def live (cold : Bool) (i : ID) : Bool :=
  !cold || decide (51 ≤ i.val ∧ i.val ≤ 60) || decide (85 ≤ i.val ∧ i.val ≤ 92) ||
    decide (i.val = 107)

def active (cold : Bool) (i : ID) : List (Edge ID) :=
  if live cold i then (matrix i).filter (fun e => live cold e.dst) else []

def project (cold : Bool) (x : ID → ℝ) (i : ID) : ℝ := if live cold i then x i else 0

theorem full (i : ID) : live false i = true := rfl

theorem active_full (i : ID) : active false i = matrix i := by
  simp [active,full]

theorem project_full (x : ID → ℝ) : project false x = x := rfl

def flag (e : Edge ID) : Bool := live true e.dst || (book e.dst).word.contains .a

theorem marked_edges :
    ∀ i : ID, live true i = false ∨ (matrix i).all flag = true := by
  decide +kernel

theorem cold_word (w : Word) (hw : Leaf.a ∈ w) (v : Draw q) (x : State q) :
    read v 0 x w = 0 := by
  induction w with
  | nil => simp at hw
  | cons h w ih =>
    rw [cons_read]
    rcases List.mem_cons.mp hw with he|he
    · subst h
      rw [Leaf.value,zero_mul]
    rw [ih he,mul_zero]

theorem cold_zero [Fintype κ] (P : κ → State q) (W : ℝ → κ → ℝ) (t : ℝ)
    {i : ID} (ha : (book i).word.contains .a) : moments P W 0 book t i = 0 := by
  have hh : Leaf.a ∈ (book i).word := by simpa using ha
  simp only [moments,avg,Diagram.eval,cold_word _ hh]
  simp

theorem restrict_row (q : ℕ) (d : Data) (x : ID → ℝ)
    (u : List (Edge ID)) (hu : u.all flag)
    (hx : ∀ i, (book i).word.contains .a → x i = 0) :
    applyRow q d (project true x) (u.filter fun e => live true e.dst) = applyRow q d x u := by
  induction u with
  | nil => rfl
  | cons e s ih =>
    rw [List.all_cons,Bool.and_eq_true] at hu
    by_cases hl : live true e.dst = true
    · simp only [List.filter_cons,hl,↓reduceIte,cons_row,ih hu.2,project]
    have hm : (book e.dst).word.contains .a = true :=
      (Bool.or_eq_true_iff.mp hu.1).resolve_left hl
    simp only [List.filter_cons,hl,Bool.false_eq_true,↓reduceIte,cons_row,ih hu.2,hx _ hm,mul_zero,zero_add]

#print axioms marked_edges
#print axioms restrict_row

end Splice
end
end Landau.Sharp
