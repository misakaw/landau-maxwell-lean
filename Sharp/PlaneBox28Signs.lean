module
public import Sharp.PlaneBox28Coordinates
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


theorem fisherN_pos (hp : 0 < p) (hu : p < 1) (hy : y ≤ 1) (hz : y^2 ≤ 1) :
    0 < fisherN p y := by
  have hw := positive_width hp hu
  have hv := sub_pos.mpr hu
  have h₁ := mul_nonneg (sub_nonneg.mpr hy) (mul_nonneg (sq_nonneg p) hw.le)
  rcases le_total 0 (band p^2-p^5*(1+p)) with h|h
  · have ha : 0 < p - p^2*width p := by
      rw [width]
      linarith only [mul_pos hp hv,pow_pos hp 4]
    rw [fisherN]
    linarith only [ha,h₁,mul_nonneg (sq_nonneg y) h]
  have h₂ := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz) h
  have he : fisherN p 1 =
      p*(1-p)*(9+p+3*p^2+15*p^3+8*p^4)/9 := by
    unfold fisherN width band
    ring
  have ha : 0 < fisherN p 1 := he.symm ▸ (by positivity :
    0 < p*(1-p)*(9+p+3*p^2+15*p^3+8*p^4)/9)
  unfold fisherN at ha ⊢
  linarith only [ha,h₁,h₂]

theorem info_pos (hp : 0 < p) (hu : p < 1) (hy : y ≤ 1) (hz : y^2 ≤ 1) :
    0 < infoGap p y :=
  div_pos (fisherN_pos hp hu hy hz)
    (mul_pos (mul_pos (positive_width hp hu) (positive_det hp hu hz))
      (positive_factor hp hu hy))

theorem speed_nonneg (hp : 0 < p) (hu : p < 1) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (hz : y^2 ≤ 1) (hs : 1-p ≤ 9/25) : 0 ≤ speedBound p y := by
  have h₁ : 0 ≤ capP (1-p) := mul_nonneg (sq_nonneg _) (by linarith)
  have h₂ : 0 ≤ capQ (1-p) := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ capP (1-p)+capQ (1-p)+y*(capP (1-p)-capQ (1-p)) := by
    linarith only [mul_nonneg (show 0 ≤ 1+y by linarith) h₁,
      mul_nonneg (sub_nonneg.mpr hy') h₂]
  have hf := positive_factor hp hu hy'
  have hh := sub_nonneg.mpr hz
  rw [speedBound,resN]
  positivity

#print axioms info_pos
#print axioms speed_nonneg

end PlaneBox

end
end Landau.Sharp
