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


variable {I V : ℝ}

theorem price (hd : Sector p x y) :
    9/4*x*Real.sqrt y ≤ fee x y (side p x y) := by
  have hx := hd.1.1
  have hy := hd.1.2.2.2.1
  have hq := hd.2.1
  have he := Real.sq_sqrt hy
  unfold fee side
  split_ifs
  · let a := 3/8+3/4*x
    have ha : 0 < a := by unfold a;positivity
    have hp : 81/64 ≤ a*(27/8-27/5*x) := by
      unfold a
      nlinarith only [hx,hq]
    apply le_of_mul_le_mul_left _ ha
    have hs := sq_nonneg (a*Real.sqrt y-9/8*x)
    unfold a at *
    linarith only [hs,mul_le_mul_of_nonneg_right hp (sq_nonneg x),
      congrArg (fun z => (3/8+3/4*x)^2*z) he]
  nlinarith only [sq_nonneg (Real.sqrt y-6*x),he]

theorem first_bound (hd : Sector p x y)
    (hj : 0 ≤ I) (hi : x^2*I ≤ hotJ p x y) (hv : V ≤ x^2*rateH x y) :
    hotRoom p x y + fraction x * hotDebit p y + flux x y (hotOffset p) I V ≤
      first p x y (side p x y) := by
  have hx := hd.1.1
  obtain ⟨_,hw,_,hh,_⟩ := positive hd
  have hg := root_charge hx (show 0 < x*weightH y by positivity) hj
    (by positivity : 0 ≤ x^2*rateH x y) hv
  rw [show x^2*rateH x y/(2*(x*weightH y)) = x*rateH x y/(2*weightH y)
      by field_simp] at hg
  have he : signTerm p x y*(x^2*I) ≤ side p x y*signTerm p x y*hotJ p x y := by
    unfold side
    split_ifs with h
    · rw [one_mul];exact mul_le_mul_of_nonneg_left hi h
    rw [zero_mul,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)
  unfold first flux
  unfold signTerm at he ⊢
  linarith only [he,hg]

theorem second_bound (hd : Sector p x y)
    (hj : 0 ≤ I) (hi : x^2*I ≤ x*coldJ p x y) (hv : V ≤ x*rateC x y) :
    coldRoom p x y + fraction x * coldDebit p x y + flux x y (coldOffset p x) I V ≤
      second p x y := by
  have hx := hd.1.1
  have hy := hd.1.2.2.2.1
  obtain ⟨_,_,hk,_,hh⟩ := positive hd
  have hg := root_charge hx hk hj (by positivity : 0 ≤ x*rateC x y) hv
  have hq : 0 ≤ sideTariff x/2-coldOffset p x*y :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (offset_upper hd.1).2 hy).trans (by positivity))
  unfold second flux
  rw [mul_div_assoc] at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hi hq]

#print axioms price
#print axioms first_bound
#print axioms second_bound

end PlaneBlend

end
end Landau.Sharp
