module
public import Sharp.PlaneCert28PData
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4096 in
theorem rowsP_identity (x y : ℝ) :
    4656612873077392578125000000 * linFPnum x y =
      x^8 * evalRows (10*y-5) (1-5*x) rowsP := by
  unfold linFPnum linPprime linPbar linQbar linFnum
    linDn linAn linC linE linR linU remTime
  norm_num [evalRows,evalRow,rowsP]
  ring

theorem linFPnum_positive {x y : ℝ} (hx : 0 < x) (hu : x ≤ 1/5)
    (hy : 1/2 ≤ y) (hv : y ≤ 3/5) : 0 < linFPnum x y := by
  have h := mul_pos (pow_pos hx 8) (rows_pos hx.le hu hy hv rowsP_positive)
  rw [← rowsP_identity] at h
  exact pos_of_mul_pos_right h (by norm_num)

#print axioms linFPnum_positive

end PlaneAxis

end
end Landau.Sharp
