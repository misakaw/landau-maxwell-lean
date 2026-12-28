module
public import Sharp.TriMoment28Maps
public import Sharp.TriMoment28Den
public import Sharp.TriMoment28Input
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
open Estimates (velocity scaleFactor lower upper)
open Landau.Velocity (vdot)

def toMat (A : ℕ → ℕ → ℝ) : TriGauss.Mat := Matrix.of (fun i j => A i.val j.val)
def toVec (v : ℕ → ℝ) : TriGauss.Point := fun i => v i.val
def given (q : ℝ) (w : State) := realAt q (lift w)

theorem quadratic_eq (A : Input ℝ) (v : ℕ → ℝ) :
    A.quadratic v = vdot (toVec v) (toMat A.chord4 *ᵥ toVec v) := by
  simp [Input.quadratic,Input.applyChord,vdot,toMat,toVec,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ]
  ring

theorem after_eq (A : Input ℝ) (B : ℕ → ℕ → ℝ) :
    toMat (A.after B) = toMat B * toMat A.chord4 := by
  ext i j
  simp [toMat,Input.after,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem product_eq (A : Input ℝ) (B C : ℕ → ℕ → ℝ) :
    A.product B C =
      Matrix.trace (toMat B * toMat A.chord4 * (toMat C * toMat A.chord4)) := by
  rw [← after_eq,← after_eq]
  simp [Input.product,Input.part,toMat,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem sym_eq (q : ℝ) (w : State) :
    toMat ((given q w).sym 6) = mat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem dsym_eq (q : ℝ) (w : State) :
    toMat ((given q w).sym 0) = dmat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem given_width (q : ℝ) (w : State) : (given q w).s = Estimates.width q := by
  simp [given,realAt,Input.s,Input.u,Estimates.width]

@[simp] theorem given_speed (q : ℝ) (w : State) : (given q w).speed = velocity q := by
  simp [given,realAt,Input.speed,Input.u,velocity]

def sigma (q : ℝ) (w : State) := Estimates.width q • (1 : TriGauss.Mat) + mat w
def flowSigma (q : ℝ) (w : State) := velocity q • (1 : TriGauss.Mat) + dmat w

theorem cov_eq (q : ℝ) (w : State) :
    toMat (given q w).cov = sigma q w := by
  rw [sigma,← sym_eq q]
  ext i j
  by_cases h : i = j
  · subst j
    simp [toMat,Input.cov]
  · simp [toMat,Input.cov,h,show i.val ≠ j.val from fun he => h (Fin.ext he)]

theorem vel_eq (q : ℝ) (w : State) :
    toMat (given q w).vel = flowSigma q w := by
  rw [flowSigma,← dsym_eq q]
  ext i j
  by_cases h : i = j
  · subst j
    simp [toMat,Input.vel]
  · simp [toMat,Input.vel,h,show i.val ≠ j.val from fun he => h (Fin.ext he)]

def rawChord (q : ℝ) (P : TriGauss.Mat) :=
  (lower q+upper q) • (1 : TriGauss.Mat) - P

theorem chord_eq (q : ℝ) (w : State) :
    toMat (given q w).chord4 = (4:ℝ) • rawChord q (sigma q w) := by
  have hm : (given q w).mid4 = 4*(lower q+upper q-Estimates.width q) := by
    rw [Input.mid4,given_width,lower,upper]
    simp [given,realAt,Input.u]
    ring
  rw [rawChord,sigma,← sym_eq q]
  ext i j
  by_cases h : i = j
  · subst j
    simp [toMat,Input.chord4,hm]
    change _ - ((4:ℕ):ℝ)*_ = _
    push_cast
    ring
  · simp [toMat,Input.chord4,h,show i.val ≠ j.val from fun he => h (Fin.ext he)]
    left
    change ((4:ℕ):ℝ) = 4
    norm_num

end Rotation

#print axioms Rotation.product_eq
#print axioms Rotation.cov_eq
#print axioms Rotation.chord_eq

end
end Landau.Sharp.TriMoment
