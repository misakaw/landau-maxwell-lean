module
public import Sharp.Orientation29Sum
public import Mathlib.Tactic.LinearCombination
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

def projected (k : Fin d) (x z : Space d) (α : ℝ) (p : Pair d) :=
  (turn (cold k p.1 p.2) α *ᵥ x) ⬝ᵥ z

def defect (k : Fin d) (x z : Space d) :=
  𝔼 p, ((second k x z p)^2 - (cross k x z p)^2)

theorem projected_eq (k : Fin d) (x z : Space d) (α : ℝ) (p : Pair d) :
    projected k x z α p = x ⬝ᵥ z + Real.sin α * cross k x z p +
      (1-Real.cos α)*second k x z p := by
  simp only [projected,turn,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    add_dotProduct,smul_dotProduct,smul_eq_mul,cross,second]

theorem projected_sq (k : Fin d) (x z : Space d) (α : ℝ) (p : Pair d) :
    (projected k x z α p)^2 =
      (x ⬝ᵥ z)^2 + (2*(x ⬝ᵥ z)*Real.sin α)*cross k x z p +
      (2*(x ⬝ᵥ z)*(1-Real.cos α))*second k x z p +
      (2*Real.sin α*(1-Real.cos α))*(cross k x z p*second k x z p) +
      (2*(1-Real.cos α))*(cross k x z p)^2 +
      (1-Real.cos α)^2*((second k x z p)^2 - (cross k x z p)^2) := by
  rw [projected_eq]
  linear_combination (cross k x z p)^2 * Real.sin_sq_add_cos_sq α

theorem projected_mean (hx : x k = 0) (z : Space d) (α : ℝ) :
    (𝔼 p, projected k x z α p) =
      x ⬝ᵥ z + (1-Real.cos α)*(-2*((d:ℝ)-2)*(x ⬝ᵥ z) / d / d) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  simp only [projected_eq,Finset.expect_add_distrib,← Finset.mul_expect,
    Fintype.expect_const,cross_avg,second_avg hx,mul_zero,add_zero]

theorem projected_square (hx : x k = 0) (hz : z k = 0) (α : ℝ) :
    (𝔼 p, (projected k x z α p)^2) =
      (x ⬝ᵥ z)^2 + (1-Real.cos α)*
        (4*((x ⬝ᵥ x)*(z ⬝ᵥ z)-((d:ℝ)-1)*(x ⬝ᵥ z)^2)/d/d) +
        (1-Real.cos α)^2*defect k x z := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  simp only [projected_sq,Finset.expect_add_distrib,← Finset.mul_expect,
    Fintype.expect_const,cross_avg,second_avg hx,square_avg hx hz,mixed_avg,defect]
  ring

#print axioms projected_mean
#print axioms projected_square

end Orientation
end
end Landau.Sharp
