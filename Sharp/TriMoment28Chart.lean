module
public import Sharp.TriMoment28Cold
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

open scoped Matrix MatrixOrder

variable {s : ℝ} {P R : TriGauss.Mat}

def factorAt (s : ℝ) (i : Fin 3) := if i = 0 then s else Real.sqrt s

def scaleMat (s : ℝ) : TriGauss.Mat := Matrix.diagonal (factorAt s)
def scaleInv (s : ℝ) : TriGauss.Mat := Matrix.diagonal (fun i => (factorAt s i)⁻¹)
def rescale (s : ℝ) (P : TriGauss.Mat) := scaleInv s * P * scaleInv s
def liftCov (s : ℝ) (P : TriGauss.Mat) := scaleMat s * P * scaleMat s

theorem factor_pos' (hs : 0 < s) (i : Fin 3) : 0 < factorAt s i := by
  unfold factorAt
  split <;> positivity

@[simp] theorem trans_scale (s : ℝ) : (scaleMat s)ᵀ = scaleMat s := Matrix.diagonal_transpose _
@[simp] theorem trans_inv (s : ℝ) : (scaleInv s)ᵀ = scaleInv s := Matrix.diagonal_transpose _

theorem scale_mul_inv (hs : 0 < s) : scaleMat s * scaleInv s = 1 := by
  rw [scaleMat,scaleInv,Matrix.diagonal_mul_diagonal]
  simpa only [Matrix.diagonal_one] using congrArg Matrix.diagonal
    (show (fun i => factorAt s i * (factorAt s i)⁻¹) = (fun _ : Fin 3 => (1:ℝ)) from
      funext fun i => mul_inv_cancel₀ (factor_pos' hs _).ne')

theorem inv_mul_scale (hs : 0 < s) : scaleInv s * scaleMat s = 1 := by
  simpa only [Matrix.transpose_mul,trans_scale,trans_inv,Matrix.transpose_one] using
    congrArg Matrix.transpose (scale_mul_inv hs)

theorem lift_rescale (hs : 0 < s) (P : TriGauss.Mat) :
    liftCov s (rescale s P) = P := by
  unfold liftCov rescale
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,scale_mul_inv hs,Matrix.one_mul,
    Matrix.mul_assoc,inv_mul_scale hs,Matrix.mul_one]

theorem rescale_lift (hs : 0 < s) (P : TriGauss.Mat) :
    rescale s (liftCov s P) = P := by
  unfold liftCov rescale
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inv_mul_scale hs,Matrix.one_mul,
    Matrix.mul_assoc,scale_mul_inv hs,Matrix.mul_one]

theorem lift_apply (s : ℝ) (P : TriGauss.Mat) (i j : Fin 3) :
    liftCov s P i j = factorAt s i * P i j * factorAt s j := by
  rw [liftCov,scaleMat,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem rescale_apply (s : ℝ) (P : TriGauss.Mat) (i j : Fin 3) :
    rescale s P i j = (factorAt s i)⁻¹ * P i j * (factorAt s j)⁻¹ := by
  rw [rescale,scaleInv,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem rescale_pos (hs : 0 < s) (hp : P.PosDef) : (rescale s P).PosDef := by
  have hi : Function.Injective (scaleInv s).mulVec := by
    intro x y he
    have hh := congrArg (Matrix.mulVec (scaleMat s)) he
    simpa only [Matrix.mulVec_mulVec,scale_mul_inv hs,Matrix.one_mulVec] using hh
  simpa [rescale] using hp.conjTranspose_mul_mul_same hi

theorem inv_rescale (hs : 0 < s) (hp : P.PosDef) :
    (rescale s P)⁻¹ = liftCov s P⁻¹ := by
  apply Matrix.inv_eq_left_inv
  unfold rescale liftCov
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) (scaleMat s),
    ← Matrix.mul_assoc (scaleMat s),scale_mul_inv hs,Matrix.one_mul,
    Matrix.mul_assoc _ (P⁻¹),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),Matrix.mul_one,
    scale_mul_inv hs]

theorem rescale_mono (s : ℝ) (h : P ≤ R) : rescale s P ≤ rescale s R := by
  simpa only [rescale,trans_inv] using sandwich (scaleInv s) h

theorem lift_mono (s : ℝ) (h : P ≤ R) : liftCov s P ≤ liftCov s R := by
  simpa only [liftCov,trans_scale] using sandwich (scaleMat s) h

theorem Caged.rescale {k : ℝ} (h : Caged k P R) (s : ℝ) :
    Caged k (Rotation.rescale s P) (Rotation.rescale s R) := by
  simpa only [Rotation.rescale,trans_inv] using h.transport (scaleInv s)

end Rotation

#print axioms Rotation.rescale_pos
#print axioms Rotation.inv_rescale

end
end Landau.Sharp.TriMoment
