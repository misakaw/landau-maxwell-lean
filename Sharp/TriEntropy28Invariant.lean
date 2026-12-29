module
public import Sharp.TriEntropy28PushScore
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

theorem Proper.change_probe (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y : Fin n → Point3) (H : Point3) (i : Fin n) :
    probe (changeCov L (C i)) (changeVec L (Y i)) (changeVec L H)
      (observation w (fun j => changeCov L (C j)) (fun j => changeVec L (Y j))) =
    probe (C i) (Y i) H (observation w C Y) := by
  let P := fun i => changeCov L (C i)
  let Z := fun i => changeVec L (Y i)
  let f (X : Point3) := normal (P i) (Z i) X * dot3 (changeVec L H) (observation w P Z X)
  have hr := (h.change hl).regular Z
  have hf : Continuous f :=
    ((hr.smooth i).mul (Bayes.Regular.obs3 hr (changeVec L H))).continuous
  have ht := diagonal_integral hl f hf
  have he (X : Point3) : f (changeVec L X) =
      (Matrix.diagonal L).det⁻¹ * (normal (C i) (Y i) X * dot3 H (observation w C Y X)) := by
    unfold f P Z
    rw [change_normal hl (h.spd i),change_pair,h.change_observation hl,mul_assoc]
  simp_rw [he] at ht
  rw [integral_const_mul] at ht
  exact mul_left_cancel₀ (inv_pos.mpr (change_det hl)).ne' ht.symm

theorem Proper.change_action (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y H : Fin n → Point3) :
    action w (fun i => changeCov L (C i)) (fun i => changeVec L (Y i))
      (fun i => changeVec L (H i)) = action w C Y H := by
  rw [(h.change hl).action_eq,h.action_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h.change_probe hl Y (H i) i)

#print axioms Proper.change_action

end TriEntropy
end
end Landau.Sharp
