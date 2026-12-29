module
public import Sharp.Intrinsic29Angle
public import Sharp.Intrinsic29Units
public import Sharp.Rim29Rotation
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
theorem hot_damping (d : ℕ) (l ξ u v : ℝ) :
    Real.exp (-(v-u))*hotUnit d l ξ u = hotUnit d l ξ v * Real.exp (v-u) := by
  have he : Real.exp (-(v-u))*Real.exp (-2*u) = Real.exp (-2*v)*Real.exp (v-u) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold hotUnit
  rw [← mul_assoc,← mul_assoc,he]
  ring

theorem cold_damping (d : ℕ) (l ξ u v : ℝ) :
    Real.exp (-(v-u))*coldUnit d l ξ u =
      coldUnit d l ξ v * Real.exp (beta d*(v-u)) := by
  have he : Real.exp (-(v-u))*Real.exp (-(1+beta d)*u) =
      Real.exp (-(1+beta d)*v)*Real.exp (beta d*(v-u)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold coldUnit
  rw [← mul_assoc,← mul_assoc,he]
  ring

theorem hot_cross (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) (l : ℝ) :
    let H := lapse d ξ r (θ^2)
    Real.exp (-H)*(Real.sin (angle d ξ r θ)*coldUnit d l ξ (instant d ξ r)) =
      hotUnit d l ξ (instant d ξ (r+θ^2))*(θ*outHot d ξ r θ) := by
  intro H
  let u := instant d ξ r
  let v := instant d ξ (r+θ^2)
  let D := Real.sqrt (Intrinsic.width d ξ)
  have he : Real.exp (-H)*Real.exp (-(1+beta d)*u) =
      Real.exp (-2*v)*Real.exp (H+(1-beta d)*u) := by
    rw [← Real.exp_add,← Real.exp_add]
    have h : H = v-u := rfl
    rw [h]
    congr 1
    ring
  have hw : D^2 = Intrinsic.width d ξ := Real.sq_sqrt (width_nonneg hd ha.width)
  rw [angle_sin,outHot,hotUnit,coldUnit]
  let L := Real.sqrt (pace d ξ r (θ^2))
  let U := Real.sinc (angle d ξ r θ)
  let C := Real.sqrt (baseVar d l ξ)
  change Real.exp (-H)*(θ*D*L*U*(Real.exp (-(1+beta d)*u)*C*D)) =
    Real.exp (-2*v)*C*Intrinsic.width d ξ*(θ*(Real.exp (H+(1-beta d)*u)*L*U))
  rw [← hw]
  linear_combination θ*D^2*L*U*C*he

theorem cold_cross (d : ℕ) (l ξ r θ : ℝ) :
    let H := lapse d ξ r (θ^2)
    Real.exp (-H)*(-Real.sin (angle d ξ r θ)*hotUnit d l ξ (instant d ξ r)) =
      coldUnit d l ξ (instant d ξ (r+θ^2))*(-θ*Intrinsic.width d ξ*outCold d ξ r θ) := by
  intro H
  let u := instant d ξ r
  let v := instant d ξ (r+θ^2)
  have he : Real.exp (-H)*Real.exp (-2*u) =
      Real.exp (-(1+beta d)*v)*Real.exp (beta d*H-(1-beta d)*u) := by
    rw [← Real.exp_add,← Real.exp_add]
    rw [show H = v-u from rfl]
    congr 1
    ring
  rw [angle_sin,outCold,hotUnit,coldUnit]
  let D := Real.sqrt (Intrinsic.width d ξ)
  let L := Real.sqrt (pace d ξ r (θ^2))
  let U := Real.sinc (angle d ξ r θ)
  let C := Real.sqrt (baseVar d l ξ)
  change Real.exp (-H)*(-(θ*D*L*U)*(Real.exp (-2*u)*C*Intrinsic.width d ξ)) =
    Real.exp (-(1+beta d)*v)*C*D*(-θ*Intrinsic.width d ξ*(Real.exp (beta d*H-(1-beta d)*u)*L*U))
  linear_combination -θ*D*L*U*C*Intrinsic.width d ξ*he

#print axioms hot_cross
#print axioms cold_cross

end Hinge
end
end Landau.Sharp
