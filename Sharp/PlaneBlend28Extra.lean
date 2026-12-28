module
public import Sharp.PlaneBlend28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBlend

open PlaneMix PlaneAxis PlaneBox PlaneHeat PlaneTilt
open Landau.Dynamics Landau.Velocity.Atom

variable {x y p : ℝ}


variable {η : Measure (Space 2)} {j i : Fin 2} {δ : ℝ}

open Blur.Plane

def trial (p x b w r : ℝ) :=
  p*(1/x+1/2) - 4*p^2 - 2*b*(-p+2*p^2) + b^2*(p-p^2) +
  2*speed p x*(r-b*w)+(speed p x)^2*w

theorem trial_bound (ht : 0 < t) (hδ : 0 ≤ δ) {W L : ℝ}
    (hw : Blur.sideMix η j i t t = δ*W) (hl : Blur.sideHalf η j i t = δ*L) (b : ℝ) :
    Blur.extra η δ t j i (speed (u t) (scale t)) b ≤ δ*trial (u t) (scale t) b W L := by
  have hk := mul_le_mul_of_nonneg_left (inv_time ht)
    (mul_nonneg hδ (Real.exp_pos (-2*t)).le)
  rw [Blur.extra,Blur.rotationCost,hw,hl,trial]
  unfold u scale
  linarith only [hk]

theorem trialHot (hd : Sector p x y) :
    trial p x (hot p) (w p) (dw p) ≤ x*hotA x := by
  let coeff : List ℕ := [0, 0, 0, 52734375000, 585351562500, 1812438281250, 2505178546875, 1699708556250, 523402608600, 49049911152]
  have hx := hd.1.1
  have hu := hd.2.1
  have hp := hd.1.p_range.1
  have hh := PlaneBox.series_nonneg (x:=25/3*x) (by positivity) (by linarith) coeff
  have he : 3814697265625*(8*x^2*((1+p))^2)*
      (x*hotA x-trial p x (hot p) (w p) (dw p)) =
        PlaneBox.series (25/3*x) coeff := by
    unfold trial speed hot w dw hotA fraction
    rw [lag_factor,show 1-p=x by linarith only [hd.1.2.2.1] ]
    field_simp
    rw [hd.1.2.2.1]
    norm_num [coeff,PlaneBox.series]
    ring
  rw [← he] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

theorem trialCold (hd : Sector p x y) :
    trial p x (cold p) (v p) (dv p) ≤ coldA x := by
  let coeff : List ℕ := [0, 0, 0, 1400756835937500000, 12094299316406250000, 46617319335937500000, 105447775561523437500, 154640285736328125000, 153114237607851562500, 103149710754567187500, 46329584280303796875, 13107642011039936250, 2058900834865008600, 129082927268946888]
  have hx := hd.1.1
  have hu := hd.2.1
  have hp := hd.1.p_range.1
  have hh := PlaneBox.series_nonneg (x:=25/3*x) (by positivity) (by linarith) coeff
  have he : 1490116119384765625*(8*x^2*((1+p)*(1+p^2))^2)*
      (coldA x-trial p x (cold p) (v p) (dv p)) =
        PlaneBox.series (25/3*x) coeff := by
    unfold trial speed cold v dv coldA fraction
    rw [transverse_factor,show 1-p=x by linarith only [hd.1.2.2.1] ]
    field_simp
    rw [hd.1.2.2.1]
    norm_num [coeff,PlaneBox.series]
    ring
  rw [← he] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

#print axioms trialCold
#print axioms trialHot

end PlaneBlend

end
end Landau.Sharp
