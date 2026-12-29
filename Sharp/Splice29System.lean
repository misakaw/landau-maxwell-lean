module
public import Sharp.Splice29Table
public import Sharp.Splice29Seed
public import Sharp.Splice29ODE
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


structure Path (q : ℕ) (c : ℝ → Data) (y : ID → ℝ) (x : ℝ → ID → ℝ) : Prop where
  start : x 0 = y
  flow : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun r => x r i)
    (applyRow q (c t) (x t) (matrix i)) t

variable [NeZero q] [Fintype κ] {P : κ → State q} {W : ℝ → κ → ℝ}
  {a : ℝ} {c : ℝ → Data} {g : Fin q → ℝ}
theorem realize (l : Law (poly view 4) (Sill.system q a c) (Sill.start g) P W) :
    Path q c (seed a g) (moments P W a book) := by
  constructor
  · funext i
    exact (initial l (checked i)).trans (book_start a g i)
  intro t ht i
  exact ode l ht (checked i)

def hotSeed (i : ID) : ℝ := if i = 0 ∨ i = 101 then 1 else 0
def coldSeed (i : ID) : ℝ := if i = 0 ∨ i = 85 then 1 else 0

theorem hot_path (l : Law (poly view 4) (Sill.system q 1 c) (Sill.start 0) P W) :
    Path q c hotSeed (moments P W 1 book) := by
  have h : seed 1 (0 : Fin q → ℝ) = hotSeed := by
    funext i
    by_cases h₀ : i = 0
    · simp [seed,hotSeed,h₀]
    by_cases h₁ : i = 101
    · simp [seed,hotSeed,h₁]
    simp [seed,hotSeed,h₀,h₁]
  exact h ▸ realize l

theorem cold_path {j : Fin q}
    (l : Law (poly view 4) (Sill.system q 0 c) (Sill.start (fun i => diag i j)) P W) :
    Path q c coldSeed (moments P W 0 book) := by
  have h : seed 0 (fun i => diag i j) = coldSeed := by
    funext i
    by_cases h₀ : i = 0
    · simp [seed,coldSeed,h₀]
    by_cases h₁ : i = 85
    · simp [seed,coldSeed,h₁,diag]
    simp [seed,coldSeed,h₀,h₁]
  exact h ▸ realize l

#print axioms hot_path
#print axioms cold_path

end Splice
end
end Landau.Sharp
