module
public import Sharp.Pack29BandEval
public import Sharp.Pack29BandA
public import Sharp.Pack29BandB
public import Sharp.Pack29BandC
public import Sharp.Pack29BandD
public import Sharp.Pack29BandE
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreBand
open Expr Set

variable {x y j w : ℝ}

theorem cert_first (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (1/10:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ value x y j w (1/10) 2 := by
  have h := check first hx hy hj hw
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5,eval_d6,eval_d7] at h
  exact h

#print axioms cert_first

theorem cert_second (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (1/10:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ value x y j w (1/10) 3 := by
  have h := check second hx hy hj hw
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5,eval_d6,eval_d7] at h
  exact h

#print axioms cert_second

theorem cert_third (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (1/10:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ value x y j w (1/4) 2 := by
  have h := check third hx hy hj hw
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5,eval_d6,eval_d7] at h
  exact h

#print axioms cert_third

theorem cert_fourth (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (1/10:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ value x y j w (1/4) 3 := by
  have h := check fourth hx hy hj hw
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5,eval_d6,eval_d7] at h
  exact h

#print axioms cert_fourth

theorem cert_last (hx : x ∈ Icc (1/10:ℝ) (1/4)) (hy : y ∈ Icc (1/10:ℝ) (1/3))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ target x y j w := by
  have h : 0 ≤ (budget X Y Z W*(1+W*0)^40).eval x y j w := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ last ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  simp only [eval_mul,eval_pow,eval_add,eval_W,val0,val1,mul_zero,add_zero,one_pow,mul_one] at h
  norm_num only [budget,average,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5,eval_d6,eval_d7] at h
  exact h

#print axioms cert_last
end CoreBand

end
end Landau.Sharp.Digits.Vector
