module
public import Sharp.PlaneHeat28Young
public import Sharp.PlaneHeat28Offsets
public import Sharp.PlaneHeat28Widths
public import Sharp.PlaneHeat28Clear
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneHeat

open PlaneMix PlaneAxis PlaneBox

variable {x y p h₁ h₂ : ℝ}


def bill (t y S B I J : ℝ) :=
  scale t*(S+(u t/scale t-B)*(scale t*y*scale t)*I+
    Real.sqrt I*Real.sqrt ((1-scale t*y)*J+scale t*y*Blur.rotationCost t B))

variable {J : ℝ}

theorem hot_bill (ht : 0 < t) (hu : chi t ≤ 1/5) (hb : Compared t)
    (hd : Domain (u t) (scale t) y) (hw : Weights (u t) (scale t) y h₁ h₂)
    (hj : 0 ≤ J) (hi : J ≤ excess (scale t*y) t) :
    bill t y (projection (scale t*y) t) (Blur.Plane.hot (u t)) J (reference 0 t) ≤
      hotCharge (u t) (scale t) y h₁ := by
  unfold bill hotCharge
  rw [← (rates ht hd).1]
  exact signed_young hd.1 hw.1 hj hd.residual_nonneg.1
    (two_residuals ht hu hb hd).1 hd.axis_prices.1 hw.2.2.1
    ((mul_le_mul_of_nonneg_left hi (sq_nonneg (scale t))).trans_eq (excesses hd).1)

theorem cold_bill (ht : 0 < t) (hu : chi t ≤ 1/5) (hb : Compared t)
    (hd : Domain (u t) (scale t) y) (hw : Weights (u t) (scale t) y h₁ h₂)
    (hj : 0 ≤ J) (hi : J ≤ excess (2-scale t*y) t) :
    bill t y (projection (2-scale t*y) t) (Blur.Plane.cold (u t)) J (reference 1 t) ≤
      coldCharge (u t) (scale t) y h₂ := by
  have he := signed_young hd.1 hw.2.1 hj hd.residual_nonneg.2
    (two_residuals ht hu hb hd).2 hd.axis_prices.2 hw.2.2.2.1
    ((mul_le_mul_of_nonneg_left hi (sq_nonneg (scale t))).trans_eq (excesses hd).2)
    (S:=projection (2-scale t*y) t)
  refine he.trans_eq ?_
  rw [coldCharge,(rates ht hd).2]
  ring

#print axioms hot_bill
#print axioms cold_bill

end PlaneHeat

end
end Landau.Sharp
