module
public import Sharp.TriMoment28Chart
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
open Landau.Velocity (vdot)

variable {s : ℝ}

/-- A lifted tensor alternates with a precision tensor, so that the product
is conjugate to its form in rescaled coordinates. -/
theorem alternate (hs : 0 < s) (A B : TriGauss.Mat) :
    liftCov s A * rescale s B = scaleMat s * (A*B) * scaleInv s := by
  unfold liftCov rescale
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) (scaleMat s),
    ← Matrix.mul_assoc (scaleMat s),scale_mul_inv hs,Matrix.one_mul,Matrix.mul_assoc _ A]

theorem alternate_trace (hs : 0 < s) (A B C D : TriGauss.Mat) :
    Matrix.trace (liftCov s A * rescale s B * (liftCov s C * rescale s D)) =
    Matrix.trace (A*B*C*D) := by
  rw [alternate hs,alternate hs,← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) (scaleInv s),
    ← Matrix.mul_assoc (scaleInv s),inv_mul_scale hs,Matrix.one_mul,
    Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    inv_mul_scale hs,Matrix.one_mul]

theorem alternate_scaled (hs : 0 < s) (A B C : TriGauss.Mat) (d r : ℝ) :
    Matrix.trace ((d • liftCov s A) * (r • rescale s B) *
      ((d • liftCov s C) * (r • rescale s B))) =
      (d*r)^2 * Matrix.trace (A*B*C*B) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,alternate_trace hs]
  ring

theorem quad_scale (s : ℝ) (X : TriGauss.Point) (P : TriGauss.Mat) :
    vdot X (rescale s P *ᵥ X) =
      vdot (scaleInv s *ᵥ X) (P *ᵥ (scaleInv s *ᵥ X)) := by
  change X ⬝ᵥ (rescale s P *ᵥ X) = (scaleInv s *ᵥ X) ⬝ᵥ (P *ᵥ (scaleInv s *ᵥ X))
  rw [rescale,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,trans_inv]

theorem quad_smul (d r : ℝ) (X : TriGauss.Point) (P : TriGauss.Mat) :
    vdot (d • X) ((r • P) *ᵥ (d • X)) = d^2*r*vdot X (P *ᵥ X) := by
  change (d • X) ⬝ᵥ ((r • P) *ᵥ (d • X)) = d^2*r*(X ⬝ᵥ (P *ᵥ X))
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

end Rotation

#print axioms Rotation.alternate_scaled
#print axioms Rotation.quad_scale

end
end Landau.Sharp.TriMoment
