module
public import Sharp.Pack29Lower
public import Sharp.Pack29Upper
public import Sharp.Pack29Budget
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial
open Expr Set

theorem num85 (x y z w : ℝ) : eval x y z w 85 = 85 := by
  rw [eval_val]
  norm_num

theorem num2 (x y z w : ℝ) : eval x y z w 2 = 2 := by
  rw [eval_val]
  norm_num

theorem num90 (x y z w : ℝ) : eval x y z w 90 = 90 := by
  rw [eval_val]
  norm_num

theorem num3 (x y z w : ℝ) : eval x y z w 3 = 3 := by
  rw [eval_val]
  norm_num

theorem num46 (x y z w : ℝ) : eval x y z w 46 = 46 := by
  rw [eval_val]
  norm_num

theorem num4 (x y z w : ℝ) : eval x y z w 4 = 4 := by
  rw [eval_val]
  norm_num

theorem num50 (x y z w : ℝ) : eval x y z w 50 = 50 := by
  rw [eval_val]
  norm_num

theorem num150 (x y z w : ℝ) : eval x y z w 150 = 150 := by
  rw [eval_val]
  norm_num

theorem num60 (x y z w : ℝ) : eval x y z w 60 = 60 := by
  rw [eval_val]
  norm_num

theorem num130 (x y z w : ℝ) : eval x y z w 130 = 130 := by
  rw [eval_val]
  norm_num

theorem num20 (x y z w : ℝ) : eval x y z w 20 = 20 := by
  rw [eval_val]
  norm_num

theorem num1 (x y z w : ℝ) : eval x y z w 1 = 1 := by
  rw [eval_val]
  norm_num

theorem num8 (x y z w : ℝ) : eval x y z w 8 = 8 := by
  rw [eval_val]
  norm_num

theorem num104 (x y z w : ℝ) : eval x y z w 104 = 104 := by
  rw [eval_val]
  norm_num

theorem num70 (x y z w : ℝ) : eval x y z w 70 = 70 := by
  rw [eval_val]
  norm_num

theorem num100 (x y z w : ℝ) : eval x y z w 100 = 100 := by
  rw [eval_val]
  norm_num

theorem num0 (x y z w : ℝ) : eval x y z w 0 = 0 := by
  rw [eval_val]
  norm_num

theorem check {x y j w : ℝ} {c : Radix} {f : Expr}
    (hv : verify c ⟨0,1,1⟩ ⟨0,1,3⟩ ⟨0,1,3⟩ ⟨2,5,20⟩ f = true)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ f.eval x y j w := by
  refine Vector.nonneg ?_ ?_ ?_ ?_ hv ?_ ?_ ?_ ?_
  all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
  all_goals constructor <;> linarith

/-- Derivative of the normalized correction in the running fraction. -/
def rate (x y j : ℝ) : ℝ :=
  (x*85-x^2*90+x^3*46-4+j*(4-50*x+150*x^2-60*x^3)+130*y*x^4)/20

/-- Running fraction, terminal width, reciprocal transverse dimension
and the normalized Taylor remainder are the four coordinates.
The last parameter selects one of the two adjoint weight endpoints. -/
def value (x y j w k : ℝ) : ℝ :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let P := 2-s
  let K := 2*n-s*(2*n*(1+2*j)/3+s*w)
  let D := P+j*(P-s*K)
  let R := 1-s*D
  let M := 1+j*R
  let L := 2*u*U
  let a := 2*U*(n*(P-s*K)+u*y*(2-x))
  let b := 2*U*n*R+y*(2*u-U*x)
  let v := L*s*(2-x)-(2*u-U*x)
  let h := U*K*D+b*K-a*D
  let t := k*(1-x)*(1-2*y*U)
  let r := u-y*t
  let l := 2*U*u+j*t
  let V := (U*M-2*U*j*n*s*R+2*u*y-2*U*s-j*s*y*v)*l+2*j*r*s*v
  let F := 2*s*((h+y*u*(4-3*x)*L*K)^2+h^2)+8*s*y*v*h*K+8*s*y^2*v^2*K^2*D
  let G := 2*K*(D*V-M*l*b)^2+2*j*s^2*(2*U*K*D-h)^2*M*l^2+
    2*n*u^2*(U*(1-2*s)*D-b)^2*K*M*l^2
  4*u^3*y^3*(2+j*rate x y j*P^2)*L^2*K^2*D^2*M*l-
    P^2*U*(j*r*F*D*M*l+y*K*G)

def cost (y j w : ℝ) : ℝ :=
  let n := 1+j
  let u := 1-y
  let P := 2-y
  let B := 2*n*(1+2*j)/3+y*w
  let K := 2*n-y*B
  let D := P+j*(P-y*K)
  let g := (104+70*j+130*y)/100
  2*(n+j*K-B)*D*P+2*(n*P*(P-y*K)-u^2*K)*K-g*(u*K*D*P)


variable {x y j w : ℝ}

theorem first (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ value x y j w 0 := by
  have h := check lower hx hy hj hw
  norm_num only [margin,price,eval_add,eval_sub,eval_mul,num85,num2,num90,num3,num46,num4,num50,num150,num60,num130,num20,num1,num8,num104,num70,num100,num0,eval_frac,eval_pow,
    eval_X,eval_Y,eval_Z,eval_W] at h
  exact h

#print axioms first

theorem second (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ value x y j w 1 := by
  have h := check upper hx hy hj hw
  norm_num only [margin,price,eval_add,eval_sub,eval_mul,num85,num2,num90,num3,num46,num4,num50,num150,num60,num130,num20,num1,num8,num104,num70,num100,num0,eval_frac,eval_pow,
    eval_X,eval_Y,eval_Z,eval_W] at h
  exact h

#print axioms second

theorem end_le (hy : y ∈ Icc (0:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ cost y j w := by
  have h := check terminal (x:=0) (by norm_num) hy hj hw
  norm_num only [budget,eval_add,eval_sub,eval_mul,num85,num2,num90,num3,num46,num4,num50,num150,num60,num130,num20,num1,num8,num104,num70,num100,num0,eval_frac,eval_pow,
    eval_X,eval_Y,eval_Z,eval_W] at h
  exact h

#print axioms end_le
end Axial

end
end Landau.Sharp.Digits.Vector
