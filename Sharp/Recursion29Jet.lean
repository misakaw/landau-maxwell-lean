module
public import Sharp.Recursion29Stage
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
open Vista (hotAt coldAt)
open Hinge (direction position covariance dotPosition dotCovariance signal signalStep
    moves dotMoves shifts dotShifts heats dotHeats pushed)
variable {g : Grid T} {c : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
    {D : MeshData d} {L : EdgeData d} {b : ℝ} {n i₁ : ℕ}

def jet (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ ξ : ℝ) (σ : Word g.size (Sign d)) (i : ℕ) : State d :=
  pack 1 0 (position k g c σ x δ ξ i) (dotPosition k g c σ x δ ξ i)
    (covariance k g c σ δ ξ i) (dotCovariance k g c σ δ ξ i)

theorem jet_advance (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ ξ : ℝ) (σ : Word g.size (Sign d)) (i : ℕ) :
    jet k g c x δ ξ σ (i+1) =
      update k (hotAt δ T k x) (atStep d g δ ξ i) (stepSlope d g δ ξ i)
        (root d g i) 0 (direction k g c σ i) (jet k g c x δ ξ σ i) := by
  rw [jet,jet,update_pack]
  simp only [advance,dotProduct_zero,mul_zero,zero_add]
  rfl

theorem jet_paths (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Paths (Intrinsic.grid hd hT (G n))
      (left k G C (hotAt δ T k x) (positive d G δ a) n)
      (right k G C (hotAt δ T k x) (positive d G δ a) n)
      (jet k (G n) (C n) x δ (a n)) (beginAt (coldAt δ T k x)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i hi σ
  exact (jet_advance k (G n) (C n) x δ (a n) σ i).trans
    (stage_move hd hT C k (hotAt δ T k x) (D:=positive d G δ a) (n:=n) hi rfl σ
      (jet k (G n) (C n) x δ (a n) σ i)).symm

#print axioms jet_paths

end Recursion
end
end Landau.Sharp
