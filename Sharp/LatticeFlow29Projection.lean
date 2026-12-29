module
public import Sharp.LatticeFlow29Words
public import Sharp.LatticeFlow29Read
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

open Loom (Row Slots Table quadratic atWord applyTo first rest eye drift pair)
variable {Ω ι κ σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ]
  [Fintype κ] [DecidableEq κ] {n : ℕ} {t : ℝ}
  {Y : Motion Ω σ} {x : ι → Ω} {X : ℝ → Ω → Row κ}
  {V : Submodule ℝ (Ω → ℝ)} {W : ℝ → ι → ℝ} {x₀ : Ω}
  {P Q : τ → Table κ} {w : τ → ℝ}

def op (n : ℕ) (w : τ → ℝ) (P Q : τ → Table κ) :=
  Loom.action (Loom.leading n (Loom.meanDrift w Q) (Loom.squareField w P))

theorem operator_eq (w : τ → ℝ) (P Q : τ → Table κ) (z : Row κ) (a : Slots κ n) :
    op n w P Q (atWord n z) a =
      quadratic (fun i => z (a i))
        (drift w (fun u i => applyTo (Q u) z (a i)))
        (pair w (fun u i => applyTo (P u) z (a i))) Finset.univ.toList := by
  rw [op,← Loom.coeff_zero,Loom.action_eq,← Loom.rest_zero]
  simp only [applyTo,Loom.coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  change _ = w u * rest _ (fun i => applyTo (P u) z (a i))
    (fun i => applyTo (Q u) z (a i)) _ _
  rw [← multiplier,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _


omit [Fintype κ] [DecidableEq κ] in
theorem Generates.word {z : Ω → Row κ} {R B : Ω → σ → Row κ}
    (hc : ∀ y i, Coeff Y t y (fun p => z p i) (fun u => R y u i) (fun u => B y u i))
    (a : Slots κ n) :
    Generates Y t (fun p => atWord n (z p) a) (fun y =>
      quadratic (fun i => z y (a i))
        (drift Y.weight (fun u i => B y u (a i))) (pair Y.weight (fun u i => R y u (a i)))
        Finset.univ.toList) := by
  intro y
  refine ⟨fun u => first (fun i => z y (a i)) (fun i => R y u (a i)) Finset.univ.toList,
    fun u => rest (fun i => z y (a i)) (fun i => R y u (a i)) (fun i => B y u (a i))
      0 Finset.univ.toList,fun u => ?_,?_⟩
  · exact Expansion.prod fun i => hc y (a i) u
  · exact Loom.rest_zero _ _ _ _ _

/-- An affine projection may depend on time. Its explicit derivative
contributes to the drift. Pair contractions are tested before averaging
over the current state. -/
def Match (Y : Motion Ω σ) (w : τ → ℝ) (P Q : τ → Table κ)
    (X : ℝ → Ω → Row κ) (t : ℝ) : Prop :=
  ∃ (R B : Ω → σ → Row κ) (D : Ω → Row κ),
    (∀ y i, Coeff Y t y (fun p => X t p i) (fun u => R y u i) (fun u => B y u i)) ∧
    (∀ y i, HasDerivAt (fun s => X s y i) (D y i) t) ∧
    (∀ y i, drift w (fun u => applyTo (Q u) (X t y)) i =
      drift Y.weight (B y) i + D y i) ∧
    (∀ y i j, pair w (fun u => applyTo (P u) (X t y)) i j = pair Y.weight (R y) i j)

#print axioms operator_eq
#print axioms Generates.word

end LatticeFlow
end
end Landau.Sharp
