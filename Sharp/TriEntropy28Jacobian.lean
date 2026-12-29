module
public import Sharp.TriEntropy28Change
public import Landau.WalkAffine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment TriMoment.Rotation
variable {L : Point3} {Q : TriGauss.Mat} {C : Fin n → TriGauss.Mat}

theorem change_det (hl : ∀ i, 0 < L i) : 0 < (Matrix.diagonal L).det := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hl i

theorem change_pair (L V S : Point3) : dot3 (changeVec L V) S = dot3 V (changeVec L S) := by
  unfold dot3
  apply Finset.sum_congr rfl
  intro j _
  rw [change_coord,change_coord]
  ring

theorem change_normal (hl : ∀ i, 0 < L i) (h : Q.PosDef) (Y X : Point3) :
    normal (changeCov L Q) (changeVec L Y) (changeVec L X) =
      (Matrix.diagonal L).det⁻¹ * normal Q Y X := by
  have he : vdot (changeVec L X - changeVec L Y)
      (score (changeCov L Q) (changeVec L Y) (changeVec L X)) =
      vdot (X-Y) (score Q Y X) := by
    rw [show changeVec L X - changeVec L Y = changeVec L (X-Y) from
      (Matrix.mulVec_sub _ _ _).symm]
    exact (change_pair _ _ _).trans (congrArg (dot3 (X-Y)) (change_score hl h Y X))
  have hd : Real.sqrt (changeCov L Q).det = (Matrix.diagonal L).det * Real.sqrt Q.det := by
    rw [changeCov,Matrix.det_mul,Matrix.det_mul,show (Matrix.diagonal L).det * Q.det *
        (Matrix.diagonal L).det = (Matrix.diagonal L).det^2 * Q.det by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (change_det hl).le]
  unfold score at he
  unfold normal
  rw [hd,he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

open scoped ENNReal

theorem diagonal_integral (hl : ∀ i, 0 < L i) (f : Point3 → ℝ) (hf : Continuous f) :
    (∫ X, f (changeVec L X)) = (Matrix.diagonal L).det⁻¹ * ∫ X, f X := by
  let A := Matrix.diagonal L
  have ha := change_det hl
  have hmap : Measure.map A.mulVecLin (volume : Measure Point3) =
      ENNReal.ofReal A.det⁻¹ • volume := by
    simpa only [abs_of_pos (inv_pos.mpr ha)] using Real.map_matrix_volume_pi_eq_smul_volume_pi ha.ne'
  change (∫ X, f (A.mulVecLin X)) = _
  rw [← integral_map (by fun_prop : AEMeasurable A.mulVecLin volume) hf.aestronglyMeasurable,
    hmap,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,smul_eq_mul]

#print axioms change_normal
#print axioms diagonal_integral

end TriEntropy
end
end Landau.Sharp
