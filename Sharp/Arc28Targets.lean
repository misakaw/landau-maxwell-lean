module
public import Sharp.Arc28Velocity
public import Sharp.Arc28Stats
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open PlaneBox PlaneHeat TiltMixed

theorem width2_le (hs : Strip p x y) :
    width2 p x y ≤ (floorH p y)^2+2*floorH p y+3 := by
  have ht : 0 ≤ p := by linarith only [hs.1,hs.2.1.2]
  have hp : p ≤ 1 := by linarith only [hs.1,hs.2.1.1]
  have hA := (signs hs).2.1
  have hc : 0 ≤ amp x y := by
    unfold amp
    linarith only [mul_le_mul hs.2.1.2 hs.2.2.2 hs.2.2.1 (by norm_num)]
  have ha : amp x y ≤ 1 := sub_le_self _ (mul_nonneg hs.2.1.1 hs.2.2.1)
  have hj : 2*floorH p y*amp x y*p*(1+2*p)/3 ≤ 2*floorH p y := by
    calc
      _ ≤ 2*floorH p y*1*1*(1+2*1)/3 := by gcongr
      _ = _ := by ring
  have hk : amp x y^2*p^2*(13+52*p+70*p^2+60*p^3+15*p^4)/90 ≤ 3 := by
    calc
      amp x y^2*p^2*(13+52*p+70*p^2+60*p^3+15*p^4)/90 ≤
        (1:ℝ)^2*1^2*(13+52*1+70*1^2+60*1^3+15*1^4)/90 := by gcongr
      _ ≤ 3 := by norm_num
  exact add_le_add (add_le_add le_rfl hj) hk

theorem statistic_pair (h : Range q y) :
    0 ≤ extracts q y (solution q) .vq := by
  rw [statistic_vq h]
  apply nonneg_of_mul_nonneg_right _ h.x_pos
  linarith only [projection_sign h.strip]

theorem targets (h : Range q y) :
    Targets (q^2) (loss q) y (extracts q y (solution q)) :=
  ⟨statistic_unit h,controlU h,controlV h,statistic_g2 h,statistic_g4 h,statistic_q2 h,
    statistic_q4 h,statistic_pair h,statistic_hot h,statistic_cold h,
    (statistic_hot2 h).le.trans (width2_le h.strip),time_bound h⟩

#print axioms targets

end Arc

end
end Landau.Sharp
