module
public import Sharp.RampBox
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem ramp_plane {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (7/2)*x/(1+3/4*x) ≤ x*rampSource 1 x/(1+1) := by
  have hn := hx.1
  have hp := sub_nonneg.mpr hx.2
  have h : 0 ≤ (1/5)*x^0*(1-x)^6 +
      (147/50)*x^1*(1-x)^5 +
      (1523/200)*x^2*(1-x)^4 +
      (531/80)*x^3*(1-x)^3 +
      (2807/1600)*x^4*(1-x)^2 +
      (3/40)*x^5*(1-x)^1 +
      (7/40)*x^6*(1-x)^0 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold rampSource rampFactor rampB rampA rampC
  linarith only [mul_nonneg hn h]

theorem ramp_space {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (13/4)*x/(1+3/4*x) ≤ x*rampSource (1/2) x/(1+(1/2)) := by
  have hn := hx.1
  have hp := sub_nonneg.mpr hx.2
  have h : 0 ≤ (3/20)*x^0*(1-x)^6 +
      (5749/3200)*x^1*(1-x)^5 +
      (59359/12800)*x^2*(1-x)^4 +
      (227/50)*x^3*(1-x)^3 +
      (1547/800)*x^4*(1-x)^2 +
      (89/160)*x^5*(1-x)^1 +
      (1/5)*x^6*(1-x)^0 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold rampSource rampFactor rampB rampA rampC
  linarith only [mul_nonneg hn h]

theorem ramp_high {x s m z : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3))
    (hz : z ∈ Icc (0:ℝ) (3/5)) (hx : x ∈ Icc (0:ℝ) 1)
    (hz' : 0 < z) (he : s = z*x/(1+m)) :
    (1+m)*(1-2*m*s)*((3+m/2)*s/(z+(1-z)*s)-5/2*s^2) ≤
      x*rampSource m x/(1+m) := by
  have hn := hx.1
  have hp := hm.1
  have hu : 0 ≤ 1-z := by linarith [hz.2]
  have h := ramp_box hm hz hx
  have hr : (3+m/2)*s/(z+(1-z)*s) = (3+m/2)*x/(1+m+(1-z)*x) := by
    have hsp : 0 ≤ s := by rw [he];positivity
    rw [div_eq_div_iff (by positivity) (by positivity),he]
    field_simp
  rw [hr,he]
  have hq : 0 < 1+m+(1-z)*x := by positivity
  have hd : 0 < 1+m := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hn]

#print axioms ramp_plane
#print axioms ramp_space
#print axioms ramp_high

end
end Landau.Sharp
