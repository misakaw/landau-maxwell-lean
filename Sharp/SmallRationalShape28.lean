module
public import Sharp.SmallCharge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

def num (r : ℝ) := 60*r^3+82*r^2+20*r
def den (r : ℝ) := 30*r^2+36*r+9
def curveCap (r : ℝ) := (2*(1+r)+Real.sqrt (num r/(2*den r)))/(1+2*r)

theorem den_pos (hr : 0 ≤ r) : 0 < den r := by unfold den; positivity

theorem curveCap_zero : curveCap 0 = 2 := by norm_num [curveCap,num,den]

theorem curveCap_le (hr : 0 ≤ r) :
    curveCap r < 2+1/8 := by
  have hd := den_pos hr
  have he : 0 < den r*(1+18*r)^2-32*num r := by
    have hf : 0 < 9-313*r+2806*r^2 := by
      nlinarith only [sq_nonneg (5612*r-313)]
    have h3 : 0 ≤ r^3 := by positivity
    have h4 : 0 ≤ r^4 := by positivity
    unfold num den
    linear_combination hf + 33 * (mul_nonneg hr (sq_nonneg (18*r-1))) +
      132 * h3 + 9720 * h4
  have hm : Real.sqrt (num r/(2*den r)) < (1+18*r)/8 := by
    rw [Real.sqrt_lt (by unfold num; positivity) (by positivity),div_lt_iff₀ (by positivity : 0 < 2*den r)]
    linarith only [he]
  unfold curveCap
  rw [div_lt_iff₀ (by positivity : 0 < 1+2*r)]
  linarith only [hm]

theorem curveCap_lt (hr : 0 < r)
    (hb : 10 < 120*r^3+114*r^2-5*r) : curveCap r < 2 := by
  have hd := den_pos hr.le
  have he : num r < (2*r)^2*(2*den r) := by
    unfold den num
    linear_combination 2 * mul_lt_mul_of_pos_left hb hr
  have hm : Real.sqrt (num r/(2*den r)) < 2*r := by
    rw [Real.sqrt_lt (by unfold num; positivity) (by positivity),div_lt_iff₀ (by positivity : 0 < 2*den r)]
    exact he
  unfold curveCap
  rw [div_lt_iff₀ (by positivity : 0 < 1+2*r)]
  linarith only [hm]

theorem curveCap_outside (hr : 7/25 ≤ r) : curveCap r < 2 := by
  have hp : 0 < r := by linarith only [hr]
  apply curveCap_lt hp
  have hq := mul_nonneg (sub_nonneg.mpr hr) (show
    0 ≤ 120*r^2+(114+120*(7/25))*r+(114*7/25+120*(7/25)^2-5) by
      have : 0 ≤ (114*7/25+120*(7/25)^2-5:ℝ) := by norm_num
      positivity)
  linarith only [hq]

#print axioms curveCap_le
#print axioms curveCap_outside

end Small

end
end Landau.Sharp
