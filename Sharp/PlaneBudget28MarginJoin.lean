module
public import Sharp.PlaneBudget28MarginPower
public import Sharp.PlaneBudget28MarginEval
public import Sharp.PlaneBudget28MarginXBern0
public import Sharp.PlaneBudget28MarginXBern1
public import Sharp.PlaneBudget28MarginXBern2
public import Sharp.PlaneBudget28MarginXBern3
public import Sharp.PlaneBudget28MarginXBern4
public import Sharp.PlaneBudget28MarginXBern5

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PlaneAxis

theorem marginPower_to_bernstein (x y : ℝ) :
    hornerEval marginPower0 x + y*hornerEval marginPower1 x +
      y^2*hornerEval marginPower2 x + y^3*hornerEval marginPower3 x +
      y^4*hornerEval marginPower4 x + y^5*hornerEval marginPower5 x =
      marginBernRec ((25/3:ℝ)*x) (20*y-10) := by
  unfold marginBernRec
  rw [marginXBern0_identity x, marginXBern1_identity x,
    marginXBern2_identity x, marginXBern3_identity x,
    marginXBern4_identity x, marginXBern5_identity x]
  norm_num [Nat.choose,marginPower0,marginPower1,marginPower2,marginPower3,marginPower4,marginPower5,
    marginXPower0,marginXPower1,marginXPower2,marginXPower3,marginXPower4,marginXPower5,hornerEval]
  ring

theorem linInfoMargin_bernstein_identity (x y : ℝ) (hH : remH x y ≠ 0) :
    linInfoMargin x y = x^13 * marginBernRec ((25/3:ℝ)*x) (20*y-10) := by
  rw [linInfoMargin_power_identity x y hH]
  congr 1
  exact marginPower_to_bernstein x y

theorem marginBernRec_nonneg {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ marginBernRec u v := by
  have h0 := bernEvalRec_nonneg marginCoeff0 marginCoeff0_nonneg hu hu1
  have h1 := bernEvalRec_nonneg marginCoeff1 marginCoeff1_nonneg hu hu1
  have h2 := bernEvalRec_nonneg marginCoeff2 marginCoeff2_nonneg hu hu1
  have h3 := bernEvalRec_nonneg marginCoeff3 marginCoeff3_nonneg hu hu1
  have h4 := bernEvalRec_nonneg marginCoeff4 marginCoeff4_nonneg hu hu1
  have h5 := bernEvalRec_nonneg marginCoeff5 marginCoeff5_nonneg hu hu1
  have h1v : 0 ≤ 1-v := by linarith
  unfold marginBernRec
  positivity

theorem linInfoMargin_nonneg_of_box {x y : ℝ} (hx : 0 ≤ x) (hxmax : x ≤ 3/25)
    (hy : 1/2 ≤ y) (hymax : y ≤ 11/20) : 0 ≤ linInfoMargin x y := by
  have hH : remH x y ≠ 0 := by
    have hpos : 0 < remH x y := by unfold remH; nlinarith
    exact ne_of_gt hpos
  rw [linInfoMargin_bernstein_identity x y hH]
  have hu : 0 ≤ (25/3:ℝ)*x := by positivity
  have hu1 : (25/3:ℝ)*x ≤ 1 := by nlinarith
  have hv : 0 ≤ 20*y-10 := by nlinarith
  have hv1 : 20*y-10 ≤ 1 := by nlinarith
  exact mul_nonneg (pow_nonneg hx 13)
    (marginBernRec_nonneg hu hu1 hv hv1)

end PlaneAxis
end
end Landau.Sharp
