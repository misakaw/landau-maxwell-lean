module
public import Sharp.Hinge29Course
public import Sharp.Recursion29Word
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair cold blade turn coldAngle)
open March (Grid)
open BeamModel (beta)
open Branch (Word)
open Hinge (course course_fixed Fixed)
open Flex (Mat)
open scoped BigOperators Matrix
variable {T h t α : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}

def step (k : Fin d) (g : Grid T) (i : ℕ) (p : Pair d) (x : Space d) :=
  turn (cold k p.1 p.2) (coldAngle d (g.dt i)) *ᵥ x

def atStep (k : Fin d) (g : Grid T) (x : Space d) (n : ℕ)
    (c : Word g.size (Pair d)) := course k g c n *ᵥ x

theorem atStep_eq (hn : n ≤ g.size) (k : Fin d) (x : Space d)
    (c : Word g.size (Pair d)) : atStep k g x n c = Branch.run x (step k g) c n := by
  induction n with
  | zero => simp [atStep,course,Rim.orbit,Branch.run]
  | succ m ih =>
    have hi : m < g.size := hn
    rw [Branch.succ x _ c hi,← ih hi.le,atStep,course,Rim.orbit,← Matrix.mulVec_mulVec,
      Hinge.coldStep,dite_eq_left hi]
    rfl

theorem average_step (hn : n < g.size) (k : Fin d) (x : Space d)
    (f : Space d → ℝ) :
    (𝔼 c, f (atStep k g x (n+1) c)) =
      𝔼 c, 𝔼 p, f (step k g n p (atStep k g x n c)) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  simp only [atStep_eq hn,atStep_eq hn.le]
  exact Branch.step_average x (step k g) hn f

theorem atStep_zero (hx : x k = 0) (g : Grid T) (n : ℕ) (c : Word g.size (Pair d)) :
    atStep k g x n c k = 0 :=
  ((course_fixed k g c n).coord x).trans hx

theorem atStep_square (k : Fin d) (x : Space d) (g : Grid T) (n : ℕ)
    (c : Word g.size (Pair d)) :
    atStep k g x n c ⬝ᵥ atStep k g x n c = x ⬝ᵥ x :=
  (course_fixed k g c n).dot x x

#print axioms average_step

end Orientation
end
end Landau.Sharp
