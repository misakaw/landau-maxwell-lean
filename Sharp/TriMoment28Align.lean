module
public import Sharp.TriMoment28Frame
public import Sharp.TriBayes28GaussianCoordinate
public import Sharp.TriGauss28Moments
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
open TriGauss (Point score scoreQuadratic)
open Landau.Velocity (vdot)

def boostVec (M Y V : Point) : Point := fun i => V i + M i * Y i
def boostMat (M : Point) (Q P : TriGauss.Mat) : TriGauss.Mat :=
  Matrix.of fun i j => P i j + (M i + M j)*Q i j

theorem boostMat_eq (M : Point) (Q P : TriGauss.Mat) :
    boostMat M Q P = P + Matrix.diagonal M * Q + Q * Matrix.diagonal M := by
  ext i j
  rw [boostMat,Matrix.of_apply,Matrix.add_apply,Matrix.add_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem boostMat_symm {Q P : TriGauss.Mat} (hQ : Q.IsSymm) (hP : P.IsSymm) (M : Point) :
    (boostMat M Q P).IsSymm := by
  change (boostMat M Q P)ᵀ = _
  ext i j
  simp only [Matrix.transpose_apply,boostMat,Matrix.of_apply,hQ.apply j i,hP.apply j i]
  ring

theorem boost_trace {Q : TriGauss.Mat} (hQ : Q.PosDef) (M : Point) (P : TriGauss.Mat) :
    Matrix.trace (Q⁻¹ * boostMat M Q P) = Matrix.trace (Q⁻¹ * P) + 2*∑ i, M i := by
  have hunit := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  rw [boostMat_eq,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,
    ← Matrix.mul_assoc _ Q,Matrix.nonsing_inv_mul _ hunit,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mul,Matrix.trace_diagonal]
  ring

theorem boost_quad {Q : TriGauss.Mat} (hQ : Q.PosDef) (M Y X : Point) (P : TriGauss.Mat) :
    vdot (score Q Y X) (boostMat M Q P *ᵥ score Q Y X) =
    vdot (score Q Y X) (P *ᵥ score Q Y X) +
      2*∑ i, score Q Y X i * (M i * (X i-Y i)) := by
  let S := score Q Y X
  have he : Q *ᵥ S = X-Y := by
    rw [show S = Q⁻¹ *ᵥ (X-Y) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'),Matrix.one_mulVec]
  have hz : S ⬝ᵥ (Q *ᵥ (Matrix.diagonal M *ᵥ S)) =
      ∑ i, S i * (M i * (X i-Y i)) := by
    rw [hQ.isHermitian.isSymm.dotProduct_mulVec_comm, he,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal,Pi.sub_apply]
    ring
  have hx : S ⬝ᵥ (Matrix.diagonal M *ᵥ (Q *ᵥ S)) =
      ∑ i, S i * (M i * (X i-Y i)) := by
    rw [he,dotProduct]
    simp only [Matrix.mulVec_diagonal,Pi.sub_apply]
  change S ⬝ᵥ (boostMat M Q P *ᵥ S) = S ⬝ᵥ (P *ᵥ S) + _
  rw [boostMat_eq,Matrix.add_mulVec,Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dotProduct_add,dotProduct_add,hx,hz]
  unfold S
  ring

theorem align_score {Q : TriGauss.Mat} (hQ : Q.PosDef) (M Y V X : Point) (P : TriGauss.Mat) :
    scoreQuadratic Q Y (boostVec M Y V) (boostMat M Q P) X +
      (∑ i, M i * (1-X i * score Q Y X i)) = scoreQuadratic Q Y V P X := by
  rw [scoreQuadratic,scoreQuadratic,boost_quad hQ,boost_trace hQ]
  have he : vdot (score Q Y X) (boostVec M Y V) +
      (∑ i, M i * (1-X i * score Q Y X i)) +
      (∑ i, score Q Y X i * (M i * (X i-Y i))) =
      vdot (score Q Y X) V + ∑ i, M i := by
    simp only [vdot,boostVec,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith only [he]

theorem corrected_quad {n : ℕ} (Q P : Fin n → TriGauss.Mat) (Y V : Fin n → Point)
    (M : Point) (hp : ∀ i, (Q i).PosDef) :
    TriBayes.correctedSpeed3 (fun i X =>
      scoreQuadratic (Q i) (Y i) (boostVec M (Y i) (V i)) (boostMat M (Q i) (P i)) X)
      (fun i => score (Q i) (Y i)) M =
    fun i => scoreQuadratic (Q i) (Y i) (V i) (P i) := by
  funext i X
  exact align_score (hp i) _ _ _ _ _

end Rotation

#print axioms Rotation.boostMat_symm
#print axioms Rotation.corrected_quad

end
end Landau.Sharp.TriMoment
