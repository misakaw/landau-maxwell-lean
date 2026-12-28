module
public import Sharp.TriMoment28Chart
public import Sharp.TriMoment28Interpret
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
open Estimates (velocity scaleFactor)
variable {s : ℝ}

def chartDrift (i : Fin 3) : ℝ := if i = 0 then -(1/8) else -(1/2)
def logRate (s : ℝ) (i : Fin 3) : ℝ := if i = 0 then 1/s else 1/(2*s)
def logCorr (s : ℝ) (i : Fin 3) : ℝ := logRate s i + chartDrift i
def target (s : ℝ) : TriGauss.Mat :=
  Matrix.diagonal fun i => if i = 0 then (1:ℝ)/4 else 1+s

def rawVelocity (q : ℝ) (P V : TriGauss.Mat) : TriGauss.Mat :=
  Matrix.of (fun i j => V i j / velocity q -
    (logCorr (Estimates.width q) i + logCorr (Estimates.width q) j)*P i j)

def corrected (q : ℝ) (P V : TriGauss.Mat) :=
  rescale (Estimates.width q) (rawVelocity q P V)

def deltaChart (s : ℝ) (P : TriGauss.Mat) :=
  target s - rescale s P

theorem correction_eq (hw : 0 < Estimates.width q) (w : State) (i : Fin 3) :
    (given q w).correction i.val = 8*Estimates.width q*logCorr (Estimates.width q) i := by
  rw [Input.correction,given_width]
  have h₁ : (given q w).c 8 = 8 := by change ((8:ℕ):ℝ)=8;norm_num
  have h₂ : (given q w).c 4 = 4 := by change ((4:ℕ):ℝ)=4;norm_num
  rw [h₁,h₂]
  fin_cases i <;> norm_num [logCorr,logRate,chartDrift] <;> field_simp <;> ring

theorem gamma_eq (hw : 0 < Estimates.width q) (hv : 0 < velocity q) (w : State) :
    toMat (given q w).gamma =
      scaleFactor q • rawVelocity q (sigma q w) (flowSigma q w) := by
  rw [← cov_eq,← vel_eq]
  ext i j
  have h₁ : (given q w).c 8 = 8 := by change ((8:ℕ):ℝ)=8;norm_num
  simp only [toMat,Matrix.of_apply,Input.gamma,correction_eq hw,given_width,
    given_speed,h₁,rawVelocity,Matrix.smul_apply,smul_eq_mul,scaleFactor]
  field_simp

theorem limit_diag_eq (hw : 0 < Estimates.width q) (w : State) (i j : Fin 3) :
    (if i.val = j.val then (given q w).limitDiag i.val else (given q w).c 0) =
     8 * liftCov (Estimates.width q) (target (Estimates.width q)) i j := by
  rw [lift_apply,target,Matrix.diagonal_apply]
  have h₁ : (given q w).c 8 = 8 := by change ((8:ℕ):ℝ)=8;norm_num
  have h₂ : (given q w).c 2 = 2 := by change ((2:ℕ):ℝ)=2;norm_num
  have h₃ : (given q w).c 0 = 0 := by change ((0:ℕ):ℝ)=0;norm_num
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,Input.limitDiag,h₁,h₂,given_width]
    by_cases h : i = 0
    · subst i
      simp [factorAt]
      ring
    · have hi : i.val ≠ 0 := fun e => h (Fin.ext e)
      simp [factorAt,hi,h]
      linear_combination (-8*(1+Estimates.width q)) * Real.sq_sqrt hw.le
  rw [ite_eq_right h,ite_eq_right (show i.val ≠ j.val from fun he => h (Fin.ext he)),h₃]
  ring

theorem difference_eq (hw : 0 < Estimates.width q) (w : State) :
    toMat (given q w).difference =
      scaleFactor q • liftCov (Estimates.width q)
        (deltaChart (Estimates.width q) (sigma q w)) := by
  have he (s : ℝ) (P R : TriGauss.Mat) : liftCov s (P-R) = liftCov s P - liftCov s R := by
    rw [liftCov,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [deltaChart,he,lift_rescale hw,← cov_eq]
  ext i j
  have h₁ : (given q w).c 8 = 8 := by change ((8:ℕ):ℝ)=8;norm_num
  simp only [toMat,Matrix.of_apply,Input.difference,limit_diag_eq hw,given_width,
    given_speed,h₁,Matrix.smul_apply,smul_eq_mul,scaleFactor,Matrix.sub_apply]
  ring

end Rotation

#print axioms Rotation.gamma_eq
#print axioms Rotation.difference_eq

end
end Landau.Sharp.TriMoment
