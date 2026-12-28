module
public import Sharp.PlaneBox28Weighted
public import Sharp.PlaneBox28Range
public import Sharp.PlaneBox28Residual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}


theorem price_part (ht : 0 < t) (hc : chi t ≤ 1/5) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (hz : y^2 ≤ 1) :
    charge (1-y) t ≤ proj (u t) y +
      Real.sqrt (infoGap (u t) y * speedBound (u t) y) := by
  obtain ⟨hp,hu⟩ := interval ht
  rw [charge,proj_id ht hy',excess_id ht hy' hz,Real.sqrt_mul (info_pos hp hu hy' hz).le]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (residual_le ht hc hy hy')) (Real.sqrt_nonneg _)) _

theorem joint_price (ht : 0 < t) (hc : chi t ≤ 1/5) (hs : scale t ≤ 9/25)
    (hy : -1 ≤ y) (hy' : y ≤ 1) (hz : y^2 ≤ 1)
    (hw : -1 < w) (hw' : w < 1) (hm : 0 ≤ margin (u t) y w) :
    charge (1-y) t + charge (1-(-y)) t ≤ 3*u t/(1-u t) := by
  obtain ⟨hp,hu⟩ := interval ht
  have hh : -1 ≤ -y := by linarith
  have hk : -y ≤ 1 := by linarith
  have hq : (-y)^2 ≤ 1 := by rwa [neg_sq]
  have hgs : 0 ≤ gap (u t) y := (div_pos (positive_room hp hu hz)
    (mul_pos (mul_pos (positive_width hp hu) (positive_factor hp hu hy'))
      (positive_factor hp hu hk))).le
  have hr : (y*w)^2 < 1 := by
    rw [mul_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (sq_nonneg w) hz)
      (by nlinarith only [mul_pos (sub_pos.mpr hw') (sub_pos.mpr hw)])
  rw [weighted_identity hp hu hy hy' hz] at hm
  have h := weighted_bound (mul_nonneg (info_pos hp hu hy' hz).le
    (speed_nonneg hp hu hy hy' hz hs)) (mul_nonneg (info_pos hp hu hk hq).le
    (speed_nonneg hp hu hh hk hq hs)) hgs hr
    (nonneg_of_mul_nonneg_right hm (common_pos hp hu hy hy' hz))
  rw [gap_formula hp hu hy hy'] at h
  linarith only [h,price_part ht hc hy hy' hz,price_part ht hc hh hk hq]

theorem total_bound (ht : 0 < t) (hc : chi t ≤ 1/5) (hs : scale t ≤ 9/25)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (h : Covered (scale t) z) : total z t ≤ 3*u t := by
  have hx := (scale_range ht).1
  obtain ⟨w,hw,hw',hm⟩ := weights_exist hx hs hz hz' h
  have hy : -1 ≤ 1-z := by linarith
  have hy' : 1-z ≤ 1 := by linarith
  have hq : (1-z)^2 ≤ 1 := pow_le_one₀ (by linarith) hy'
  rw [show 1-scale t = u t by rw [scale,sub_sub_cancel,u] ] at hm
  have hb := joint_price ht hc hs hy hy' hq hw hw' hm
  rw [sub_sub_cancel,show 1- -(1-z) = 2-z by ring,show 1-u t = scale t by rfl] at hb
  rw [PlaneMix.total,mul_comm]
  exact (le_div_iff₀ hx).mp hb

#print axioms total_bound

end PlaneBox

end
end Landau.Sharp
