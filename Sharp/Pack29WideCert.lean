module
public import Sharp.Pack29Wide
public import Sharp.Pack29FlameEval
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreFlame
open Expr Set

def wide (y w : ℝ) := (54*y+93*w-90*w^2+260*y*w-1400*y*w^2+100*y*w*(1-10*y-8*w))/200

def wide_target (x y j w : ℝ) : ℝ :=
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
  let v := 1+y/2+y^2/3
  let a := a+L*U^2*v
  let bill := y*U^3*L*(2+v*(1-4*y))/2
  let fee := 2*y*B*U^2*(wide y w)
  2*p^2*h*(4*y*B*U^2-bill-fee-(mean y j w))+U*(y*p^2*a^2+B*h*c)

theorem val54 (x y j w : ℝ) : eval x y j w 54 = 54 := by
  rw [eval_val]
  norm_num

theorem val93 (x y j w : ℝ) : eval x y j w 93 = 93 := by
  rw [eval_val]
  norm_num

theorem val90 (x y j w : ℝ) : eval x y j w 90 = 90 := by
  rw [eval_val]
  norm_num

theorem val260 (x y j w : ℝ) : eval x y j w 260 = 260 := by
  rw [eval_val]
  norm_num

theorem val1400 (x y j w : ℝ) : eval x y j w 1400 = 1400 := by
  rw [eval_val]
  norm_num

theorem val100 (x y j w : ℝ) : eval x y j w 100 = 100 := by
  rw [eval_val]
  norm_num

variable {x y j w : ℝ}

theorem cert_wide (hx : x ∈ Icc (1/10:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) (1/8)) :
    0 ≤ wide_target x y j w := by
  have h : 0 ≤ (wide_budget X Y Z W).eval x y j w := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ wide_verify ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  norm_num only [wide_budget,average,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    val54,val93,val90,val260,val1400,val100,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4] at h
  exact h

#print axioms cert_wide

end CoreFlame

end
end Landau.Sharp.Digits.Vector
