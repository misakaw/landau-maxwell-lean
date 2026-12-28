module
public import Sharp.BlurCorrect28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


/-- Contribution from the initially transverse coordinates to the
centered two-time covariance. -/
def sideMix (μ : Measure (Space d)) (j i : Fin d) (s t : ℝ) :=
  ((Real.exp (-clockRate s t)-Real.exp (-clockAxisRate d s t))/d)*((d:ℝ)-diagonal μ j) +
    (Real.exp (-clockAxisRate d s t)-Real.exp (-2*s)*Real.exp (-2*t)) *
      (if i=j then 0 else diagonal μ i)

def sideHalf (μ : Measure (Space d)) (j i : Fin d) (t : ℝ) :=
  ((-Real.exp (-2*t)+(2+1/order d)*Real.exp (-clockAxisRate d t t))/d)*
    ((d:ℝ)-diagonal μ j) +
    (-(2+1/order d)*Real.exp (-clockAxisRate d t t)+2*Real.exp (-2*t)^2) *
      (if i=j then 0 else diagonal μ i)

theorem exp_rate (ht : 0 < t) :
    HasDerivAt (fun s => Real.exp (-clockRate s t)) (-Real.exp (-2*t)) t := by
  have hp := Real.sqrt_pos.mpr ht
  have hh := (Real.hasDerivAt_sqrt ht.ne').mul_const (Real.sqrt t)
  apply (((((hasDerivAt_id' t).add_const t).sub hh).const_mul 2).neg.exp).congr_deriv
  have he : 1/(2*Real.sqrt t)*Real.sqrt t = 1/2 := by field_simp
  simp only [Pi.neg_apply,Pi.sub_apply,Real.mul_self_sqrt ht.le,add_sub_cancel_right,he,
    neg_mul]
  ring

theorem exp_axis (d : ℕ) (ht : 0 < t) :
    HasDerivAt (fun s => Real.exp (-clockAxisRate d s t))
      (-(2+1/order d)*Real.exp (-clockAxisRate d t t)) t := by
  have hp := Real.sqrt_pos.mpr ht
  have hh := ((Real.hasDerivAt_sqrt ht.ne').mul_const (Real.sqrt t)).div_const (order d)
  apply (((((hasDerivAt_id' t).add_const t).add hh).const_mul 2).neg.exp).congr_deriv
  have he : 1/(2*Real.sqrt t)*Real.sqrt t = 1/2 := by field_simp
  simp only [Pi.neg_apply,Pi.add_apply,he,clockAxisRate]
  ring

theorem side_derivative (μ : Measure (Space d)) (j i : Fin d) (ht : 0 < t) :
    HasDerivAt (fun s => sideMix μ j i s t) (sideHalf μ j i t) t := by
  have hx := exp_rate ht
  have hy := exp_axis d ht
  have hz := (((hasDerivAt_id' t).const_mul (-2)).exp).mul_const (Real.exp (-2*t))
  apply ((((hx.sub hy).div_const (d:ℝ)).mul_const ((d:ℝ)-diagonal μ j)).add
    ((hy.sub hz).mul_const (if i=j then 0 else diagonal μ i))).congr_deriv
  unfold sideHalf
  ring

#print axioms side_derivative

end Blur

end
end Landau.Sharp
