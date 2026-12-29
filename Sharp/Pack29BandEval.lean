module
public import Sharp.Pack29Band
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreBand
open Expr Set

def b0 (y j w : ℝ) : ℝ := eval 0 y j w d0
theorem eval_d0 (x y j w : ℝ) : eval x y j w d0 = b0 y j w := rfl

def b1 (y j w : ℝ) : ℝ := eval 0 y j w d1
theorem eval_d1 (x y j w : ℝ) : eval x y j w d1 = b1 y j w := rfl

def b2 (y j w : ℝ) : ℝ := eval 0 y j w d2
theorem eval_d2 (x y j w : ℝ) : eval x y j w d2 = b2 y j w := rfl

def b3 (y j w : ℝ) : ℝ := eval 0 y j w d3
theorem eval_d3 (x y j w : ℝ) : eval x y j w d3 = b3 y j w := rfl

def b4 (y j w : ℝ) : ℝ := eval 0 y j w d4
theorem eval_d4 (x y j w : ℝ) : eval x y j w d4 = b4 y j w := rfl

def b5 (y j w : ℝ) : ℝ := eval 0 y j w d5
theorem eval_d5 (x y j w : ℝ) : eval x y j w d5 = b5 y j w := rfl

def b6 (y j w : ℝ) : ℝ := eval 0 y j w d6
theorem eval_d6 (x y j w : ℝ) : eval x y j w d6 = b6 y j w := rfl

def b7 (y j w : ℝ) : ℝ := eval 0 y j w d7
theorem eval_d7 (x y j w : ℝ) : eval x y j w d7 = b7 y j w := rfl

theorem val0 (x y j w : ℝ) : eval x y j w 0 = 0 := by
  rw [eval_val]
  norm_num

theorem val1 (x y j w : ℝ) : eval x y j w 1 = 1 := by
  rw [eval_val]
  norm_num

theorem val2 (x y j w : ℝ) : eval x y j w 2 = 2 := by
  rw [eval_val]
  norm_num

theorem val3 (x y j w : ℝ) : eval x y j w 3 = 3 := by
  rw [eval_val]
  norm_num

theorem val4 (x y j w : ℝ) : eval x y j w 4 = 4 := by
  rw [eval_val]
  norm_num

theorem val5 (x y j w : ℝ) : eval x y j w 5 = 5 := by
  rw [eval_val]
  norm_num

theorem val6 (x y j w : ℝ) : eval x y j w 6 = 6 := by
  rw [eval_val]
  norm_num

theorem val7 (x y j w : ℝ) : eval x y j w 7 = 7 := by
  rw [eval_val]
  norm_num

theorem val8 (x y j w : ℝ) : eval x y j w 8 = 8 := by
  rw [eval_val]
  norm_num

theorem val10 (x y j w : ℝ) : eval x y j w 10 = 10 := by
  rw [eval_val]
  norm_num

def charge (x y j w : ℝ) : ℝ :=
  (((((((b7 y j w)*x+b6 y j w)*x+b5 y j w)*x+b4 y j w)*x+b3 y j w)*x+b2 y j w)*x+b1 y j w)*x+b0 y j w

def mean (y j w : ℝ) : ℝ :=
  b0 y j w/1+b1 y j w/2+b2 y j w/3+b3 y j w/4+b4 y j w/5+b5 y j w/6+b6 y j w/7+b7 y j w/8

def value (x y j w g a : ℝ) : ℝ :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let p := 2-s
  let A := n*w
  let D := y*A
  let B0 := A+2*y*U
  let K := 2*n-s*(2*n*(1+2*j)/3+s*g)
  let Z := s*(p-s*K)
  let R := u^2-j*Z
  let m := (1-D)*R
  let h := 1-m
  let M := 1+j*R
  let N := 1+(j-D)*R
  let J := (y-s)*(u-j*(y-s)*(a)/4)
  let e := J*(1-B0)
  let r := u^2-e
  let l := u^2*B0+j*e
  let P := r+(u^2-n*J)*(2*B0-1)^2/8
  let L := 2*u-U
  let B := U*(1-2*n*s)
  let C := B-L
  let b := 2*u*y-s*U
  let v := 2*u*U*s*(2*y-s)+D*U-b
  let E := s*v*(2*r-l)
  let H := U-B*m+2*s*u^2*U*(4*y-3*s)+D*U+s*b
  let F := j*(1-j)*N*(C*R*l+E)^2+M*(C*(j-D)*R*l+j*E)^2
  let hr := (-8*s*(D*u^2+n*(1-D)*Z)*U^2+4*s*n*m*U^2+
        4*s^2*D*u^2*U^2-2*s*b*U+U^2*h+4*s*v^2)
  let cr := (-4*s*(1-D)*((3+j)*u^2-n*(1+n)*Z)*U^2+
        4*s^2*(1-D)*u^2*U^2+2*s*v*U+U^2*(1-D*u^2-(1-D)*Z))
  let base := L^2+u^2*U^2*(1-8*s+4*s^2)-2*s*b*U
  let tax := U^2*(1-j)*D*P*s*(2+s+s^2)*(2+y*w)
  let small := (l*(2*L*B-L^2)*m+2*L*E+r*hr+l*cr+e*base+tax)
  let num := (M*N*l*(r*H^2+h*small)+h*F)
  let den := 2*u^6*h*M*N*l
  den*(charge x y j w)-U^2*num

def target (x y j w : ℝ) : ℝ :=
  let n := 1+j
  let p := 2-y
  let U := 1-y
  let L := n*w
  let D := y*L
  let B := L+2*y*U
  let K := 2*n-y*(2*n*(1+2*j)/3+y*x)
  let R := p-y*K
  let h := K+L*R
  let Y := 2*U^2-y
  let a := 2*U^2*L+2*n*(1-D)*R-B
  let c := (1-D)*Y*(4*(U^2-n*y*R)*p-Y*R)
  2*p^2*h*(4*y*B*U^2-(mean y j w))+U*(y*p^2*a^2+B*h*c)

theorem check {x y j w : ℝ} {c : Radix} {f : Expr}
    (hv : verify c ⟨0,1,1⟩ ⟨3,10,30⟩ ⟨0,1,3⟩ ⟨0,1,1⟩ f = true)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (1/10:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ f.eval x y j w := by
  refine Vector.nonneg ?_ ?_ ?_ ?_ hv ?_ ?_ ?_ ?_
  all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
  all_goals constructor <;> linarith

end CoreBand

end
end Landau.Sharp.Digits.Vector
