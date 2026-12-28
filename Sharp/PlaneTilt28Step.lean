module
public import Sharp.PlaneTilt28Box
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


open Landau.Dynamics Landau.Velocity.Atom
variable {η : Measure (Space 2)} {B : ℝ} {j : Fin 2} {v : Space 2}

theorem enlargement (ht : 0 < t) (hb : Shift.SmoothRays η j t B) (hB : 0 < B)
    (hh : 0 < h) (v : Space 2) :
    (deriv (Shift.dilation η j t v) 1 - B*h*(r2 (Shift.off j v)/t))*h ≤
      Shift.dilation η j t v (1+h) - Shift.dilation η j t v 1 := by
  let r := Shift.raySize j t v
  let f := Shift.branch η j t (v j) (Shift.rayUnit (Shift.off j v))
  have hr : 0 ≤ r := Shift.raySize_nonneg _ _ _
  have he : (fun a => f (a*r)) = Shift.dilation η j t v := funext (Shift.branch_scale η j ht v)
  have hf : Shift.Control f (deriv f) (deriv (deriv f)) B :=
    hb (v j) _ (Shift.rayUnit_axis j v) (Shift.rayUnit_sq _)
  have hd : HasDerivAt f (deriv f (1*r)) ((fun a => a*r) 1) := hf.growth _
  have hw := hd.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const r)
  change HasDerivAt (fun a => f (a*r)) (deriv f (1*r)*(1*r)) 1 at hw
  rw [he,one_mul] at hw
  rw [hw.deriv,← he,← Shift.raySize_sq j ht v]
  change (deriv f r*r-B*h*r^2)*h ≤ f ((1+h)*r)-f (1*r)
  rw [add_mul,one_mul]
  rcases hr.eq_or_lt with h₀|h₀
  · simp [← h₀]
  exact le_trans (le_of_eq (by ring : (deriv f r*r-B*h*r^2)*h =
    (deriv f r-B*(h*r))*(h*r))) (hf.forward hB hr (mul_pos hh h₀))

theorem step_loss (ht : 0 < t) (hm : B*h ≤ 1/100)
    {a : ℝ} (ha : 0 ≤ a) : B*h*(a/t) ≤ 1/50*(a/scale t) := by
  have hx := (scale_range ht).1
  have hc : a/t ≤ 2*(a/scale t) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Shift.scale_top t) ha]
  exact (mul_le_mul hm hc (div_nonneg ha ht.le) (by norm_num)).trans_eq (by ring)

#print axioms enlargement

end PlaneTilt

end
end Landau.Sharp
