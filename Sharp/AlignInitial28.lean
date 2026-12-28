module
public import Sharp.AlignPlaneBound28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

theorem midpoint (P : Space d ≃L[ℝ] Space d) (hx : P (e j-b • w) = e j+b • w)
    (he : 2*a*b = s-r) :
    P (a • e j + r • w) - (a • e j + s • w) = ((r+s)/2) • (P w-w) := by
  rw [map_sub,map_smul] at hx
  have hpe := sub_eq_iff_eq_add.mp hx
  rw [map_add,map_smul,map_smul,hpe]
  rw [show s = r+2*a*b by linarith]
  module

def angle (t a h : ℝ) := Real.sqrt t*h/(2*a)

theorem angle_sq (ht : 0 ≤ t) (a h : ℝ) : 4*angle t a h^2 = t*h^2/a^2 := by
  rw [angle,div_pow,mul_pow,Real.sq_sqrt ht,mul_pow]
  ring

theorem start_bound (hw : w j = 0) (hW : r2 w ≤ 1) (ht : 0 ≤ t) (ha : a ≠ 0)
    (z h : ℝ) :
    r2 (turn j w hw (angle t a h) (a • e j + (Real.sqrt t*z) • w) -
      (a • e j + (Real.sqrt t*(z+h)) • w)) ≤
        t^2 * (h^2 * (z+h/2)^2 / a^2) := by
  have he : 2*a*angle t a h = Real.sqrt t*(z+h) - Real.sqrt t*z := by
    rw [angle,mul_div_cancel₀ _ (by positivity)]
    ring
  rw [midpoint _ (turn_midpoint hw _) he,r2_smul]
  refine (mul_le_mul_of_nonneg_left (turn_vector hw hW _) (sq_nonneg _)).trans_eq ?_
  rw [angle_sq ht,show (Real.sqrt t*z + Real.sqrt t*(z+h))/2 = Real.sqrt t * (z+h/2)
    by ring,mul_pow,Real.sq_sqrt ht]
  ring

#print axioms start_bound

end Align

end
end Landau.Sharp
