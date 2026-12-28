module
public import Sharp.BlurRational28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


theorem lag_factor (u : ℝ) : lag u = (1-u)*(1+u) := by unfold lag;ring

theorem transverse_factor (u : ℝ) :
    transverse u = (1-u)*(1+u)*(1+u^2) := by unfold transverse;ring

/-- After changing the initial point at the heat speed, the entire
apparent order 1/t divergence cancels in the hot coordinate. -/
theorem hot_cancel (hu : 0 < u) (hu' : u < 1) :
    bound u (hot u) (w u) (dw u) ≤ 1-u := by
  have hp := sub_pos.mpr hu'
  have he : 1-u - bound u (hot u) (w u) (dw u) =
      (1-u)^2*(2+3*u+u^2*(4-u))/(2*(1+u)^2) := by
    unfold bound heat hot w dw
    rw [lag_factor]
    field_simp
    ring
  rw [← sub_nonneg,he]
  have : 0 < 4-u := by linarith
  positivity

theorem cold_cancel (hu : 0 < u) (hu' : u < 1) :
    bound u (cold u) (v u) (dv u) ≤ 2 := by
  have hp := sub_pos.mpr hu'
  have he : 2 - bound u (cold u) (v u) (dv u) =
      (1-u)*(4+9*u+23*u^2+37*u^3+41*u^4+u^5*(23-u^3)+5*u^6*(1-u))/
        (2*(1+u)^2*(1+u^2)^2) := by
    unfold bound heat cold v dv
    rw [transverse_factor]
    field_simp
    ring
  rw [← sub_nonneg,he]
  have hh : u^3 ≤ 1 := pow_le_one₀ hu.le hu'.le
  have : 0 < 23-u^3 := by linarith
  positivity

#print axioms hot_cancel
#print axioms cold_cancel

end Blur.Plane

end
end Landau.Sharp
