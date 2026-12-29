module
public import Sharp.TriEntropy28Change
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
variable {C P : ℝ → Fin n → TriGauss.Mat} {Y V H D : ℝ → Fin n → Point3}
variable {M : Point3} {r u : ℝ}

def comoving (M : Point3) (u r : ℝ) : Point3 :=
  fun i => Real.exp ((u-r)*M i)

theorem comoving_positive (M : Point3) (u r : ℝ) (i : Fin 3) : 0 < comoving M u r i :=
  Real.exp_pos _

theorem comoving_deriv (M : Point3) (u r : ℝ) (i : Fin 3) :
    HasDerivAt (fun z => comoving M u z i) (-M i * comoving M u r i) r := by
  have h := (((hasDerivAt_id' r).const_sub u).mul_const (M i)).exp
  rw [show -M i * comoving M u r i = Real.exp ((u-r)*M i) * (-1*M i) by
    unfold comoving;ring]
  exact h

def movingVec (M : Point3) (u : ℝ) (F : ℝ → Fin n → Point3) (r : ℝ) (i : Fin n) :=
  changeVec (comoving M u r) (F r i)

def movingCov (M : Point3) (u : ℝ) (F : ℝ → Fin n → TriGauss.Mat) (r : ℝ) (i : Fin n) :=
  changeCov (comoving M u r) (F r i)

@[simp] theorem movingVec_base (M : Point3) (u : ℝ) (F : ℝ → Fin n → Point3) :
    movingVec M u F u = F u := by
  funext i j
  simp [movingVec,change_coord,comoving]

@[simp] theorem movingCov_base (M : Point3) (u : ℝ) (F : ℝ → Fin n → TriGauss.Mat) :
    movingCov M u F u = F u := by
  funext i
  ext j k
  simp [movingCov,change_entry,comoving]

theorem movingVec_deriv (i : Fin n) (u : ℝ)
    (hy : HasPointDerivAt (fun z => Y z i) (boostVec M (Y r i) (V r i)) r) :
    HasPointDerivAt (fun z => movingVec M u Y z i)
      (boostVec 0 (movingVec M u Y r i) (movingVec M u V r i)) r := by
  intro j
  simp only [boostVec, Pi.zero_apply,zero_mul,add_zero,movingVec,change_coord]
  convert (comoving_deriv M u r j).mul (hy j) using 1
  dsimp only [boostVec]
  ring

theorem movingCov_deriv (i : Fin n) (u : ℝ)
    (hc : HasMatDerivAt (fun z => C z i) (boostMat M (C r i) (P r i)) r) :
    HasMatDerivAt (fun z => movingCov M u C z i)
      (boostMat 0 (movingCov M u C r i) (movingCov M u P r i)) r := by
  intro j k
  simp only [boostMat, Matrix.of_apply,Pi.zero_apply,zero_mul,add_zero,movingCov,change_entry]
  convert ((comoving_deriv M u r j).mul (hc j k)).mul (comoving_deriv M u r k) using 1
  dsimp only [boostMat, Matrix.of_apply,Pi.mul_apply]
  ring

#print axioms movingCov_deriv
#print axioms movingVec_deriv

end TriEntropy
end
end Landau.Sharp
