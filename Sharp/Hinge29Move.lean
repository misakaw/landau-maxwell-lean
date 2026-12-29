module
public import Sharp.Hinge29Ops
public import Sharp.Hinge29Factors
public import Sharp.Intrinsic29Limits
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
abbrev Coefs := Term → ℝ

def motion (k : Fin d) (u : Space d) (w : Coefs) (θ : ℝ) :=
  block k u (1+θ^2*w .width*w .bias) (1+θ^2*w .expand)
    (θ*w .hot) (-θ*w .width*w .cold) (θ^2*w .project)

def frame (k : Fin d) (l ξ r : ℝ) :=
  diag k (hotUnit d l ξ (instant d ξ r)) (coldUnit d l ξ (instant d ξ r))

theorem motion_eq (hd : 4 ≤ d) (ha : Valid ξ r (θ^2))
    (hu : u k = 0) (hn : u ⬝ᵥ u = 1) (l : ℝ) :
    Real.exp (-lapse d ξ r (θ^2)) •
      (turn (blade (e k) u) (angle d ξ r θ)*frame k l ξ r) =
    frame k l ξ (r+θ^2)*motion k u (entries d l ξ r θ) θ := by
  rw [turn_block hu hn,motion,frame,frame,block_right hu,block_scale,block_left hu]
  simp only [Intrinsic.entries,Intrinsic.component,← hot_factor hd ha,← cold_factor hd ha,← plane_factor hd ha]
  congr 1
  · rw [mul_left_comm,show Real.exp (-lapse d ξ r (θ^2))*hotUnit d l ξ (instant d ξ r) =
        _ from hot_damping d l ξ (instant d ξ r) (instant d ξ (r+θ^2))]
    rw [lapse]
    ring
  · rw [one_mul]
    exact cold_damping d l ξ (instant d ξ r) (instant d ξ (r+θ^2))
  · exact hot_cross hd ha l
  · exact cold_cross d l ξ r θ
  · rw [mul_left_comm,show Real.exp (-lapse d ξ r (θ^2))*coldUnit d l ξ (instant d ξ r) =
        _ from cold_damping d l ξ (instant d ξ r) (instant d ξ (r+θ^2))]
    rw [lapse]
    ring

/-- The whole sequence of cold rotations can be held fixed. The
only effect on the normalized hot step is to pull back its direction. -/
theorem motion_frame (hd : 4 ≤ d) (ha : Valid ξ r (θ^2))
    (ho : Fixed k O) (hu : u k = 0) (hn : u ⬝ᵥ u = 1) (l : ℝ) :
    Real.exp (-lapse d ξ r (θ^2)) •
      (turn (blade (e k) u) (angle d ξ r θ) * (O*frame k l ξ r)) =
    O*frame k l ξ (r+θ^2)*motion k (Oᵀ *ᵥ u) (entries d l ξ r θ) θ := by
  rw [← mul_assoc,ho.hot_comm,mul_assoc,← Matrix.mul_smul,
    motion_eq hd ha ((ho.rev.coord u).trans hu) ((ho.rev.dot u u).trans hn),mul_assoc]

#print axioms motion_eq
#print axioms motion_frame

end Hinge
end
end Landau.Sharp
