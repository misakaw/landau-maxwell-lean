module
public import Sharp.ScoreChart29Block
public import Sharp.ScoreChart29Read
public import Sharp.ScoreChart29Factors
public import Sharp.PinForm29Fiber
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open Hinge (Fixed)
open FrameLaw (matrix Frame fixed)
open Flex (Mat)
variable {A D : Mat (q+1)}
variable {J : Space q ≃L[ℝ] Space q} {S : ℝ} {m : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
open Tangent (offset first last)

theorem turn_slope (hj : Align.Orthogonal J) (hm : 0 < m) (z w : Space q) :
    PinForm.slope E m z w = PinForm.slope E m (J z) (J w) := by
  refine PinForm.slope_congr E hm (hj.norm w).symm ?_
  rw [← map_smul,← map_add,hj.norm]

theorem turn_density (hj : Align.Orthogonal J)
    (p : ℝ → ℝ → ℝ → ℝ) (z w : Space q) :
    fiberDensity p z w = fiberDensity p (J z) (J w) := by
  rw [fiberDensity,fiberDensity,← map_smul,← map_add,hj.norm,hj.norm]

theorem turn_side (ha : Fixed k A) (x : Space (q+1)) :
    side k (A *ᵥ x) = orthogonal ha (side k x) := projection ha x

theorem turn_axial (ha : Fixed k A) (a : ℝ) (x y : Space (q+1)) :
    axial k a x (A *ᵥ y) = axial k a x y := by
  rw [axial,axial,ha.coord,turn_side ha,(block_isometry ha).norm]

theorem turn_first (ha : Fixed k A) (hu : Units q (v k) c S)
    (x y : Space (q+1)) :
    side k (A *ᵥ unscale k v x 1 y) =
      side k (A *ᵥ x) + Real.sqrt (S/2) • orthogonal ha (first k v y) := by
  have hs : Real.sqrt (S/2) * factor q (v k) = 1 := by rw [mul_comm,hu.inverse]
  rw [turn_side ha,turn_side ha,← first_eq hu.dim k v x,transverse,
    ← map_smul,smul_smul,hs,one_smul,map_sub]
  abel

theorem turn_offset (ha : Fixed k A) (b : ℝ) (x : Space (q+1)) :
    orthogonal ha (offset k (input k b x)) =
      factor q (input k b x k) • side k (A *ᵥ x) := by
  rw [offset_eq,map_smul,turn_side ha]

theorem add_endpoint (hu : Units q a c S) (u w : Space q) :
    factor q a • u + w = factor q a • (u + Real.sqrt (S/2) • w) := by
  rw [smul_add,smul_smul,hu.inverse,one_smul]

#print axioms turn_slope
#print axioms turn_first
#print axioms add_endpoint

end ScoreChart
end
end Landau.Sharp
