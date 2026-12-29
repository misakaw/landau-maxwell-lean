module
public import Sharp.Flex29Data
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Roll
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}

/-- Generator of a unit-speed simple rotation. Zero is admitted. -/
structure Simple (A : Mat d) : Prop where
  skew : Aᵀ = -A
  cube : A*A*A = -A

def turn (A : Mat d) (t : ℝ) :=
  1 + Real.sin t • A + (1-Real.cos t) • (A*A)

@[simp] theorem turn_zero (A : Mat d) : turn A 0 = 1 := by simp [turn]

theorem Simple.vel (h : Simple A) (t : ℝ) :
    A*turn A t = Real.cos t • A + Real.sin t • (A*A) := by
  rw [turn,mul_add,mul_add,mul_one,mul_smul_comm,mul_smul_comm,← mul_assoc,h.cube,
    smul_neg,sub_smul,one_smul]
  abel

theorem Simple.deriv (h : Simple A) (t : ℝ) (i j : Fin d) :
    HasDerivAt (fun s => turn A s i j) ((A*turn A t) i j) t := by
  have h₁ := (Real.hasDerivAt_sin t).mul_const (A i j)
  have h₂ := ((Real.hasDerivAt_cos t).const_sub 1).mul_const ((A*A) i j)
  rw [h.vel]
  simpa only [turn,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,neg_neg] using!
    (h₁.const_add ((1 : Mat d) i j)).add h₂

theorem Simple.rev (h : Simple A) (t : ℝ) :
    (turn A t)ᵀ = 1 + (-Real.sin t) • A + (1-Real.cos t) • (A*A) := by
  simp only [turn,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
    Matrix.transpose_mul,h.skew,neg_mul, mul_neg,neg_neg,smul_neg,neg_smul]

theorem product {a b : ℝ} (h : Simple A) :
    (1+(-a) • A + b • (A*A)) * (1+a • A + b • (A*A)) =
      1 + (2*b-a^2-b^2) • (A*A) := by
  have h₃ : A*(A*A) = -A := by rw [← mul_assoc,h.cube]
  have h₄ : (A*A)*(A*A) = -(A*A) := by rw [← mul_assoc,h.cube,neg_mul]
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    h₃,h₄,h.cube,smul_add,smul_neg,smul_smul,neg_smul,neg_mul]
  rw [show 2*b-a^2-b^2 = b+b-a*a-b*b by ring,sub_smul,sub_smul,add_smul,mul_comm b a]
  abel

theorem Simple.orthogonal (h : Simple A) (t : ℝ) : (turn A t)ᵀ*turn A t = 1 := by
  rw [h.rev,turn,product h]
  have he : 2*(1-Real.cos t)-Real.sin t^2-(1-Real.cos t)^2 = 0 := by
    linarith only [Real.sin_sq_add_cos_sq t]
  rw [he,zero_smul,add_zero]

theorem Simple.orthogonal' (h : Simple A) (t : ℝ) : turn A t*(turn A t)ᵀ = 1 :=
  mul_eq_one_comm.mp (h.orthogonal t)

#print axioms Simple.deriv
#print axioms Simple.orthogonal'

end Roll
end
end Landau.Sharp
