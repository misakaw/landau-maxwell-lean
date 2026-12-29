module
public import Sharp.Pack29Arc
public import Sharp.Pack29BandEval
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Tight
open Expr Set CoreBand

def value (s j z c g h : ℝ) : ℝ :=
  let u := 1-s
  let n := 1+j
  let d := 6*u*(2-s)
  let a := s*d+s^2*(6-5*s)*z
  let p := d-j*a
  let r := u^2*p^2
  let b := u*d^2-r
  let m := u^2*p*a
  let e := (1+2*j)*d^2
  let l := s*e-c*b
  let v := s*e+j*b
  let y := s*e+(j-c)*b+c*(1+2*j)*m
  2*(d^2+j*r)*(n*(g+h)+j*g^2)*l*v-
    n^2*p^2*s*(s*n*(1+2*j)*(6*d^2+j*r)*y-5*(n+j*g*u)*l*v)

theorem val19 (x y j w : ℝ) : eval x y j w 19 = 19 := by
  rw [eval_val]
  norm_num

theorem val40 (x y j w : ℝ) : eval x y j w 40 = 40 := by
  rw [eval_val]
  norm_num

theorem val50 (x y j w : ℝ) : eval x y j w 50 = 50 := by
  rw [eval_val]
  norm_num

variable {s j z : ℝ}

theorem early (hs : s ∈ Icc (1/2:ℝ) (5/8)) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ value s j z 1 (19/20) ((7-50*(s-1/2))/20) := by
  have hm : 0 ≤ (sign X Y Z 1 ((19:Expr)/20) ((7-50*(X-(1:Expr)/2))/20)).eval s j z 0 := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ v_early ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  norm_num only [value,sign,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,eval_frac,
    eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val19,val40,val50] at hm ⊢
  exact hm

#print axioms early

theorem middle (hs : s ∈ Icc (2/5:ℝ) (5/8)) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ value s j z (7/8) (19/20) ((7-40*(s-2/5))/25) := by
  have hm : 0 ≤ (sign X Y Z ((7:Expr)/8) ((19:Expr)/20) ((7-40*(X-(2:Expr)/5))/25)).eval s j z 0 := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ v_middle ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  norm_num only [value,sign,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,eval_frac,
    eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val19,val40,val50] at hm ⊢
  exact hm

#print axioms middle

theorem outer (hs : s ∈ Icc (1/3:ℝ) (4/5)) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ value s j z (3/4) 1 0 := by
  have hm : 0 ≤ (sign X Y Z ((3:Expr)/4) 1 0).eval s j z 0 := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ v_outer ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  norm_num only [value,sign,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,eval_frac,
    eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val19,val40,val50] at hm ⊢
  exact hm

#print axioms outer

theorem top (hs : s ∈ Icc (5/8:ℝ) (4/5)) (hj : j ∈ Icc (0:ℝ) (1/3))
    (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ value s j z 1 1 0 := by
  have hm : 0 ≤ (sign X Y Z 1 1 0).eval s j z 0 := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ v_top ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  norm_num only [value,sign,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,eval_frac,
    eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val19,val40,val50] at hm ⊢
  exact hm

#print axioms top

end Tight

end
end Landau.Sharp.Digits.Vector
