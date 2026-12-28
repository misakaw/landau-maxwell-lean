module
public import Sharp.PlaneTilt28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


variable {I V : ℝ}

def flux (x y b I V : ℝ) := -(b*y)*(x^2*I)+x*(Real.sqrt I*Real.sqrt V)

def mode (p x y : ℝ) := if 0 ≤ pivot p x y then (1:ℝ) else 0

theorem hot_flux (hd : Domain p x y) (hj : 0 ≤ I) (hi : x^2*I ≤ hotJ p x y)
    (hv : V ≤ x^2*hotRate x y) :
    hotRoom p x y + hotDebit p y + flux x y (hotOffset p) I V ≤
      warm p x y (mode p x y) := by
  have hx := hd.1
  have hh : 0 ≤ hotRate x y := by
    have hz := hd.amp_range.1
    have hy := hd.2.2.2.1
    have hk : 0 ≤ 31/20-x := by linarith only [hd.2.1]
    unfold hotRate
    positivity
  have hg := root_charge hx (show 0 < 5/2*x by positivity) hj
    (by positivity : 0 ≤ x^2*hotRate x y) hv
  rw [show x^2*hotRate x y/(2*(5/2*x)) = x*hotRate x y/5 by field_simp] at hg
  have he : pivot p x y*(x^2*I) ≤ mode p x y*pivot p x y*hotJ p x y := by
    unfold mode
    split_ifs with h
    · rw [one_mul];exact mul_le_mul_of_nonneg_left hi h
    rw [zero_mul,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)
  unfold warm flux
  unfold pivot at he ⊢
  linarith only [he,hg]

theorem cold_flux (hd : Domain p x y) (hj : 0 ≤ I) (hi : x^2*I ≤ x*coldJ p x y)
    (hv : V ≤ x*coldRate x y) :
    coldRoom p x y + coldDebit p x y + flux x y (coldOffset p x) I V ≤
      cool p x y := by
  have hx := hd.1
  have hy := hd.2.2.2.1
  have hk : 0 < sideTariff x := by unfold sideTariff;linarith only [hd.2.1]
  have hh : 0 ≤ coldRate x y := by
    have hz := hd.amp_range.1
    have hc : 0 ≤ 11/2-27/4*x := by linarith only [hd.2.1]
    unfold coldRate
    positivity
  have hg := root_charge hx hk hj (by positivity : 0 ≤ x*coldRate x y) hv
  have hq : 0 ≤ sideTariff x/2-coldOffset p x*y :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (offset_upper hd).2 hy).trans (by positivity))
  unfold cool flux
  rw [mul_div_assoc] at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hi hq]

#print axioms hot_flux
#print axioms cold_flux

end PlaneTilt

end
end Landau.Sharp
