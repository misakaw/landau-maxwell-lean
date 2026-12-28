module
public import Sharp.PlaneHeat28Data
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


theorem scale_tangent (ht : 0 < t) : scale t ≤ t*(1+u t) := by
  let f (r : ℝ) := r*(1+u r) - (1-u r)
  have hf (r : ℝ) : HasDerivAt f (1-(2*r+1)*u r) r := by
    have he : HasDerivAt u (u r*(-2)) r := by
      unfold u
      simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (-2)).exp)
    exact (((hasDerivAt_id' r).mul (he.const_add 1)).sub
      (he.const_sub 1)).congr_deriv (by ring)
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f':=fun r => 1-(2*r+1)*u r)
    · exact fun r _ => (hf r).continuousAt.continuousWithinAt
    · exact fun r _ => (hf r).hasDerivWithinAt
    intro r _
    have hp : 0 < u r := Real.exp_pos _
    have hh : Real.exp (2*r)*u r = 1 := by
      rw [u,← Real.exp_add,show 2*r + -2*r = 0 by ring,Real.exp_zero]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*r))
      hp.le).trans_eq hh)
  have he : f 0 = 0 := by norm_num [f,u]
  exact sub_nonneg.mp (he ▸ hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le :
    0 ≤ t*(1+u t) - (1-u t))

theorem spin_floor (ht : 0 < t) :
    1 + 1/(2*t)-1/scale t ≤ 1/2 := by
  have hx := (scale_range ht).1
  have he := scale_tangent ht
  rw [show u t = 1-scale t by unfold u scale;ring] at he
  field_simp
  linarith

theorem spin_eq (ht : 0 < t) (B : ℝ) :
    Blur.rotationCost t B =
    u t*(1+1/(2*t)-1/scale t) + u t/scale t*(scale t*B-(2*u t-1))^2 := by
  have hx := (scale_range ht).1
  have h : scale t = 1-u t := rfl
  rw [Blur.rotationCost,← show u t = Real.exp (-2*t) from rfl]
  field_simp
  rw [h]
  ring

theorem spin_le (ht : 0 < t) (B : ℝ) :
    scale t*Blur.rotationCost t B ≤
      u t*(scale t/2+(scale t*B-(2*u t-1))^2) := by
  have hx := (scale_range ht).1
  have hp := (PlaneBox.interval ht).1
  rw [spin_eq ht,mul_add]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (spin_floor ht) hp.le) hx.le) _).trans_eq
    (by field_simp)

#print axioms spin_le

end PlaneHeat

end
end Landau.Sharp
