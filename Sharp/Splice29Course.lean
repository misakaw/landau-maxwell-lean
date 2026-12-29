module
public import Sharp.Splice29Cold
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


def source (cold : Bool) : ID → ℝ :=
  project cold (if cold then coldSeed else hotSeed)

structure Course (q : ℕ) (c : ℝ → Data) (cold : Bool) (x : ℝ → ID → ℝ) : Prop where
  start : x 0 = source cold
  flow : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun r => x r i)
    (applyRow q (c t) (x t) (active cold i)) t

variable {c : ℝ → Data} {x : ℝ → ID → ℝ}

theorem hot_course (h : Path q c hotSeed x) : Course q c false x := by
  refine ⟨h.start,fun t ht i => ?_⟩
  rw [active_full]
  exact h.flow t ht i

theorem cold_course [Fintype κ] {P : κ → State q} {W : ℝ → κ → ℝ}
    (h : Path q c coldSeed (moments P W 0 book)) :
    Course q c true (fun t => project true (moments P W 0 book t)) := by
  refine ⟨congrArg (project true) h.start,fun t ht i => ?_⟩
  by_cases hl : live true i = true
  · have ha := (marked_edges i).resolve_left (by simp [hl])
    rw [active,ite_eq_left hl,restrict_row q _ _ _ ha (fun _ he => cold_zero P W t he)]
    simpa only [project,hl,↓reduceIte] using! h.flow t ht i
  simp only [project,active,hl,Bool.false_eq_true,↓reduceIte,applyRow,List.map_nil,List.sum_nil]
  exact hasDerivAt_const _ _

#print axioms hot_course
#print axioms cold_course

end Splice
end
end Landau.Sharp
