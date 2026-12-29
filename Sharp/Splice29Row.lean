module
public import Sharp.Splice29Rules
public import Sharp.Splice29Contract
public import Sharp.Splice29Edge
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

def accept (B : ι → Diagram) (n : ℕ) : Terms → List (Ticket ι) → Bool
  | [],[] => true
  | t::z,c::u => check n t (B c.dst) c.power c.swaps && accept B n z u
  | _,_ => false

def row (m : Diagram) (u : List (Ticket ι)) :=
  edges (twiceAt m.word) u

def validRow (B : ι → Diagram) (m : Diagram) (u : List (Ticket ι)) : Bool :=
  decide (m.word.length ≤ 4) && m.word.all short && accept B m.count (twiceAt m.word) u

theorem accepted [NeZero q] {n : ℕ} {z : Terms} {u : List (Ticket ι)}
    (h : accept B n z u) (a : ℝ) (x : State q) (d : Data) :
    (q:ℝ)^n*(𝔼 v, total v d a x z) =
      applyRow q d (fun i => (B i).eval a x) (edges z u) := by
  induction z generalizing u with
  | nil => cases u <;> simp_all [accept,total,edges,applyRow]
  | cons t z ih =>
    cases u with
    | nil => simp [accept] at h
    | cons c u =>
      obtain ⟨hc,hu⟩ := Bool.and_eq_true_iff.mp h
      simp_rw [cons_total]
      rw [Finset.expect_add_distrib,mul_add,ih hu,edges,cons_row,contract a x hc]
      rfl

theorem generator_eq [NeZero q] {m : Diagram} {u : List (Ticket ι)}
    (h : validRow B m u) (a : ℝ) (x : State q) (d : Data) :
    m.gen d a x = applyRow q d (fun i => (B i).eval a x) (row m u) := by
  obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,hw⟩ := Bool.and_eq_true_iff.mp hv
  rw [Diagram.gen,← total_avg d a x hw]
  exact accepted ht _ _ _

#print axioms generator_eq

end Splice
end
end Landau.Sharp
