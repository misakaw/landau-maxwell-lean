module
public import Sharp.Orientation29Word
public import Sharp.Orientation29Rate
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

def factor (d : ℕ) (g : Grid T) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1+g.dt n*damping d (g.dt n))*factor d g n

theorem mean_projection (hd : 2 ≤ d) (hx : x k = 0) (z : Space d) (hn : n ≤ g.size) :
    (𝔼 c, atStep k g x n c ⬝ᵥ z) = factor d g n * (x ⬝ᵥ z) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  induction n with
  | zero => simp [factor,atStep,course,Rim.orbit]
  | succ i ih =>
    have hi : i < g.size := hn
    rw [average_step hi k x (fun v => v ⬝ᵥ z),factor,mul_assoc,← ih hi.le,
      Finset.mul_expect]
    exact Finset.expect_congr rfl fun c _ =>
      mean_step hd (g.nonneg hi) (atStep_zero hx g i c) z

def square (k : Fin d) (g : Grid T) (x z : Space d) (n : ℕ) :=
  𝔼 c, ((atStep k g x n c ⬝ᵥ z)^2 - offset d x z)

def errorTerm (k : Fin d) (g : Grid T) (x z : Space d) (n : ℕ) :=
  𝔼 c, defect k (atStep k g x n c) z

theorem square_zero (k : Fin d) (g : Grid T) (x z : Space d) :
    square k g x z 0 = (x ⬝ᵥ z)^2 - offset d x z := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  simp [square,atStep,course,Rim.orbit]

theorem square_succ (hd : 2 ≤ d) (hx : x k = 0) (hz : z k = 0) (hn : n < g.size) :
    square k g x z (n+1) = (1+g.dt n*(-2*sincSq d (g.dt n)))*square k g x z n +
      g.dt n ^ 2 * (scaleSq d (g.dt n))^2 * errorTerm k g x z n := by
  unfold square errorTerm
  rw [average_step hn k x (fun v => (v ⬝ᵥ z)^2-offset d x z),
    Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun c _ => ?_
  have hu := square_step hd (g.nonneg hn) (atStep_zero hx g n c) hz
  have he : offset d (atStep k g x n c) z = offset d x z := by
    rw [offset,atStep_square,offset]
  rw [he,mul_pow,show 1-2*g.dt n*sincSq d (g.dt n) =
    1+g.dt n*(-2*sincSq d (g.dt n)) by ring] at hu
  exact hu

#print axioms mean_projection
#print axioms square_succ

end Orientation
end
end Landau.Sharp
