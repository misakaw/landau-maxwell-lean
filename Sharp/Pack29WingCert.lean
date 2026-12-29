module
public import Sharp.Pack29WingEval
public import Sharp.Pack29WingA
public import Sharp.Pack29WingB
public import Sharp.Pack29WingC
public import Sharp.Pack29WingD
public import Sharp.Pack29WingE
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreWing
open Expr Set

variable {x y j w : ℝ}

theorem cert_first (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ 8*w+10*y) :
    0 ≤ value x y j w (1/10) 2 := by
  obtain ⟨z,hz,H⟩ := reach hy hw ha
  have h := check first hx hy hj hz
  rw [focused,H] at h
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5] at h
  exact h

#print axioms cert_first

theorem cert_second (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ 8*w+10*y) :
    0 ≤ value x y j w (1/10) 3 := by
  obtain ⟨z,hz,H⟩ := reach hy hw ha
  have h := check second hx hy hj hz
  rw [focused,H] at h
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5] at h
  exact h

#print axioms cert_second

theorem cert_third (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ 8*w+10*y) :
    0 ≤ value x y j w (1/4) 2 := by
  obtain ⟨z,hz,H⟩ := reach hy hw ha
  have h := check third hx hy hj hz
  rw [focused,H] at h
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5] at h
  exact h

#print axioms cert_third

theorem cert_fourth (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ 8*w+10*y) :
    0 ≤ value x y j w (1/4) 3 := by
  obtain ⟨z,hz,H⟩ := reach hy hw ha
  have h := check fourth hx hy hj hz
  rw [focused,H] at h
  norm_num only [margin,price,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5] at h
  exact h

#print axioms cert_fourth

theorem cert_last (hx : x ∈ Icc (1/10:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ 8*w+10*y) :
    0 ≤ target x y j w := by
  obtain ⟨z,hz,H⟩ := reach hy hw ha
  have h : 0 ≤ (focus (budget X Y Z W)).eval x y j z := by
    refine Vector.nonneg ?_ ?_ ?_ ?_ last ?_ ?_ ?_ ?_
    all_goals norm_num [Proper, Segment.lo, Segment.hi, Set.mem_Icc] at *
    all_goals constructor <;> linarith
  rw [focused,H] at h
  norm_num only [budget,average,eval_add,eval_mul,eval_neg,eval_pow,eval_sub,
    eval_frac,eval_X,eval_Y,eval_Z,eval_W,val0,val1,val2,val3,val4,val5,val6,val7,val8,val10,
    eval_d0,eval_d1,eval_d2,eval_d3,eval_d4,eval_d5] at h
  exact h

#print axioms cert_last
end CoreWing

end
end Landau.Sharp.Digits.Vector
