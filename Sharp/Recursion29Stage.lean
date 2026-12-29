module
public import Sharp.Recursion29Coeffs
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

def front (k : Fin d) (b : ℝ) (D : MeshData d) (n i : ℕ) := leading k b (D n i)
def back (k : Fin d) (b : ℝ) (D : MeshData d) (n i : ℕ) := trailing k b (D n i)

def left (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (b : ℝ) (D : MeshData d) := moving k G C (front k b D)

def right (k : Fin d) (G : ℕ → Grid T) (C : ∀ n, Word (G n).size (Pair d))
    (b : ℝ) (D : MeshData d) := moving k G C (back k b D)

theorem stage_move (hd : 4 ≤ d) (hT : 0 < T)
    (C : ∀ n, Word (G n).size (Pair d)) (k : Fin d) (b : ℝ)
    (hi : i₁ < (G n).size) (he : (D n i₁).1 = root d (G n) i₁)
    (σ : Word (G n).size (Sign d)) (X : State d) :
    pathStep (Intrinsic.grid hd hT (G n))
      (left k G C b D n) (right k G C b D n) i₁ (σ ⟨i₁,hi⟩) X =
      update k b (D n i₁).2.1 (D n i₁).2.2.1 (root d (G n) i₁) (D n i₁).2.2.2
        (direction k (G n) (C n) σ i₁) X := by
  have hh := step_eq k b (D n i₁) (direction k (G n) (C n) σ i₁) X
  rw [he,Hinge.direction,dite_eq_left hi] at hh
  rw [Hinge.direction,dite_eq_left hi]
  exact hh

theorem left_aligned (k : Fin d) (G : ℕ → Grid T)
    (C : ∀ n, Word (G n).size (Pair d)) (b : ℝ) (D : MeshData d) (n i : ℕ) :
    Loom.aligned (uniform (Sign d)) (left k G C b D n i) :=
  (leading_linear k b _).aligned k _

theorem front_aligned (k : Fin d) (b : ℝ) (D : MeshData d) (n i : ℕ) :
    Loom.aligned (uniform (Sign d)) (fixed k (front k b D) n i) :=
  (leading_linear k b _).aligned k _

theorem scaled_step (k : Fin d) (b θ : ℝ) (D : Data d) (u : Space d) (X : State d) :
    applyTo (Loom.step θ (leading k b D u) (trailing k b D u)) X =
      X + θ • first k b D.2.1 D.2.2.1 D.2.2.2 u X +
        θ^2 • second k b D.2.1 D.2.2.1 D.1 u X :=
  eval_step (first_linear k b D.2.1 D.2.2.1 D.2.2.2 u)
    (second_linear k b D.2.1 D.2.2.1 D.1 u) _ _

#print axioms stage_move
#print axioms scaled_step

end Recursion
end
end Landau.Sharp
