module
public import Sharp.SplitHeat29RectangleCompare
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

def decay (a t : ℝ) := Real.exp (-(2*a)*t)

theorem decay_deriv (a t : ℝ) :
    HasDerivAt (decay a) (-(2*a)*decay a t) t := by
  apply (((hasDerivAt_id' t).const_mul (-(2*a))).exp).congr_deriv
  unfold decay
  ring

theorem power_small (ht : 0 < t) (hj : j ∈ Icc (0:ℝ) 1) :
    decay j t ≤ 1-j*scale t := by
  refine compare (g:=fun s => 1-j*scale s) ht (2*j) ?_ (decay_deriv j)
    (fun s => ((Chord.scale_ode s).const_mul j).const_sub 1) ?_
  · simp [decay,scale]
  intro s hs
  linarith only [mul_nonneg (mul_nonneg hj.1 (sub_nonneg.mpr hj.2)) (positive hs.1).le]

theorem power_large (ht : 0 < t) (hj : 1 ≤ j) :
    1-j*scale t ≤ decay j t := by
  refine compare (f:=fun s => 1-j*scale s) ht (2*j) ?_
    (fun s => ((Chord.scale_ode s).const_mul j).const_sub 1) (decay_deriv j) ?_
  · simp [decay,scale]
  intro s hs
  linarith only [mul_nonneg (mul_nonneg (le_trans zero_le_one hj)
    (sub_nonneg.mpr hj)) (positive hs.1).le]

theorem quadratic (ht : 0 < t) (hj : j ∈ Icc (0:ℝ) (1/3)) :
    1-(1+2*j)*scale t*(1-j*scale t) ≤ decay (1+2*j) t := by
  refine compare (f:=fun s => 1-(1+2*j)*scale s*(1-j*scale s)) ht (2*(1+2*j)) ?_
    (fun s => (((Chord.scale_ode s).const_mul (1+2*j)).mul
      (((Chord.scale_ode s).const_mul j).const_sub 1)).const_sub 1)
    (decay_deriv (1+2*j)) ?_
  · simp [decay,scale]
  intro s _
  have hp := mul_nonneg (mul_nonneg (mul_nonneg
    (show 0 ≤ 1+2*j by linarith [hj.1]) hj.1) (show 0 ≤ 1-2*j by linarith [hj.2]))
      (sq_nonneg (scale s))
  linarith only [hp]

theorem decay_lower (ht : 0 < t) (hy : scale t ≤ 1/3) (hj : 0 ≤ j) :
    1-3*j*scale t/2 ≤ decay j t := by
  have h : (1+2*t)*(1-scale t) ≤ 1 := by
    rw [scale,sub_sub_cancel,neg_mul,Real.exp_neg,← div_eq_mul_inv,
      div_le_one (Real.exp_pos _),add_comm]
    exact Real.add_one_le_exp _
  have hu : 2*t ≤ 3*scale t/2 := by nlinarith only [h,mul_le_mul_of_nonneg_left hy ht.le]
  unfold decay
  linarith only [Real.add_one_le_exp (-(2*j)*t),mul_le_mul_of_nonneg_left hu hj]

#print axioms quadratic
#print axioms decay_lower

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
