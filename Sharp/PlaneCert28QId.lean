module
public import Sharp.PlaneCert28QData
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
theorem rowsQ_identity (x y : ℝ) :
    22737367544323205947875976562500000 * linGQnum x y =
      x^6 * evalRows (10*y-5) (1-5*x) rowsQ := by
  unfold linGQnum linQprime linPbar linQbar linGnum linLLnum linJnum
    linDn linAn linC linE linR linU remTime
  norm_num [evalRows,evalRow,rowsQ]
  ring

theorem linGQnum_positive {x y : ℝ} (hx : 0 < x) (hu : x ≤ 1/5)
    (hy : 1/2 ≤ y) (hv : y ≤ 3/5) : 0 < linGQnum x y := by
  have h := mul_pos (pow_pos hx 6) (rows_pos hx.le hu hy hv rowsQ_positive)
  rw [← rowsQ_identity] at h
  exact pos_of_mul_pos_right h (by norm_num)

#print axioms linGQnum_positive

end PlaneAxis

end
end Landau.Sharp
