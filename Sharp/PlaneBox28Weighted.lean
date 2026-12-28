module
public import Sharp.PlaneBox28Signs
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


def common (p y : ℝ) :=
  (width p)^2 * (factor p y)^2 * (factor p (-y))^2 * det p y * (1+p^2)

theorem common_pos (hp : 0 < p) (hu : p < 1) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (hz : y^2 ≤ 1) : 0 < common p y := by
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy'
  have hg := positive_factor hp hu (show -y ≤ 1 by linarith)
  have hd := positive_det hp hu hz
  unfold common
  positivity

theorem weighted_gap (hp : 0 < p) (hu : p < 1) (hy : -1 ≤ y) (hy' : y ≤ 1) :
    common p y * gap p y ^ 2 = room p y ^ 2 * det p y * (1+p^2) := by
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy'
  have hg := positive_factor hp hu (show -y ≤ 1 by linarith)
  unfold common gap
  field_simp

theorem weighted_term (hp : 0 < p) (hu : p < 1) (hy' : y ≤ 1) (hz : y^2 ≤ 1)
    (w : ℝ) :
    common p y * ((1+y*w)*(infoGap p y*speedBound p y)) = width p * term p y w := by
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy'
  have hd := positive_det hp hu hz
  unfold common infoGap speedBound term
  field_simp
  unfold factor
  ring

theorem weighted_identity (hp : 0 < p) (hu : p < 1) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (hz : y^2 ≤ 1) (w : ℝ) :
    margin p y w = common p y * ((1-(y*w)^2)*(gap p y)^2 -
      2*(1+y*w)*(infoGap p y*speedBound p y) -
      2*(1-y*w)*(infoGap p (-y)*speedBound p (-y))) := by
  have hm := weighted_term hp hu (show -y ≤ 1 by linarith)
    (show (-y)^2 ≤ 1 by rwa [neg_sq]) w
  have he : common p (-y) = common p y := by
    unfold common det
    rw [neg_neg,neg_sq]
    ring
  rw [he] at hm
  rw [margin,← weighted_gap hp hu hy hy']
  linear_combination 2*(weighted_term hp hu hy' hz w) + 2*hm

theorem weighted_bound {A B G r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : 0 ≤ G) (hr : r^2 < 1)
    (h : 0 ≤ (1-r^2)*G^2-2*(1+r)*A-2*(1-r)*B) :
    Real.sqrt A + Real.sqrt B ≤ G := by
  have hs : (1-r^2)*(Real.sqrt A+Real.sqrt B)^2 +
      ((1+r)*Real.sqrt A-(1-r)*Real.sqrt B)^2 = 2*(1+r)*A+2*(1-r)*B := by
    linear_combination (2*(1+r))*(Real.sq_sqrt ha) + (2*(1-r))*(Real.sq_sqrt hb)
  apply le_of_sq_le_sq _ hg
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  linarith only [h,hs,sq_nonneg ((1+r)*Real.sqrt A-(1-r)*Real.sqrt B)]

#print axioms weighted_identity
#print axioms weighted_bound

end PlaneBox

end
end Landau.Sharp
