module
public import Sharp.PlaneCert28IData
public import Sharp.PlaneBudget28MarginPower
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

set_option maxHeartbeats 9500000 in
set_option maxRecDepth 8192 in
theorem rowsI_identity (x y : ℝ) (hH : remH x y ≠ 0) :
    767386154620908200740814208984375000 * linInfoMargin x y =
      x^13 * evalRows (10*y-5) (1-5*x) rowsI := by
  rw [linInfoMargin_power_identity x y hH,mul_left_comm]
  congr 1
  norm_num [marginPower0,marginPower1,marginPower2,marginPower3,marginPower4,
    marginPower5,hornerEval,evalRows,evalRow,rowsI]
  ring

theorem linInfoMargin_positive {x y : ℝ} (hx : 0 < x) (hu : x ≤ 1/5)
    (hy : 1/2 ≤ y) (hv : y ≤ 3/5) : 0 < linInfoMargin x y := by
  have hy' : 0 < y := by linarith
  have hH : 0 < remH x y := by rw [remH]; positivity
  have h := mul_pos (pow_pos hx 13) (rows_pos hx.le hu hy hv rowsI_positive)
  rw [← rowsI_identity _ _ hH.ne'] at h
  exact pos_of_mul_pos_right h (by norm_num)

#print axioms linInfoMargin_positive

end PlaneAxis

end
end Landau.Sharp
