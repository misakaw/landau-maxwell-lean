module
public import Sharp.TriEntropy28Jacobian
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

theorem Proper.change_law (h : Proper w C) (hl : ∀ i, 0 < L i) (Y : Fin n → Point3) (X : Point3) :
    law w (fun i => changeCov L (C i)) (fun i => changeVec L (Y i)) (changeVec L X) =
      (Matrix.diagonal L).det⁻¹ * law w C Y X := by
  unfold law density kernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [change_normal hl (h.spd i)]
  ring

theorem Proper.change_observation (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y : Fin n → Point3) (X : Point3) :
    changeVec L (observation w (fun i => changeCov L (C i))
      (fun i => changeVec L (Y i)) (changeVec L X)) = observation w C Y X := by
  let P := fun i => changeCov L (C i)
  let Z := fun i => changeVec L (Y i)
  let D := (Matrix.diagonal L).det⁻¹
  have hd : D ≠ 0 := (inv_pos.mpr (change_det hl)).ne'
  funext j
  rw [change_coord]
  let U (B : Fin n → TriGauss.Mat) (F : Fin n → Point3) (R : Point3) :=
    numerator w (kernel B F) (fun i A => field B F i A j) R
  have hu : L j * U P Z (changeVec L X) = D * U C Y X := by
    unfold U numerator kernel field P Z D
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrFun (change_score hl (h.spd i) (Y i) X) j
    rw [change_coord] at hi
    dsimp only
    rw [change_normal hl (h.spd i),← hi]
    ring
  change L j * -(U P Z (changeVec L X) / law w P Z (changeVec L X)) =
    -(U C Y X / law w C Y X)
  rw [mul_neg,← mul_div_assoc,hu,h.change_law hl, mul_div_mul_left _ _ hd]

#print axioms Proper.change_observation

end TriEntropy
end
end Landau.Sharp
