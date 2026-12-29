module
public import Sharp.Lift29HotPrice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {A : Scheme d} {L : ℝ → ℝ} {W : ℝ → Form d} {H : ℝ → ℝ}


def outlay (P v : ℝ) (H : ℝ → ℝ) (s : ℝ) :=
  P*v*(Real.exp (2*s)*H s*s/2+(2-2*Real.exp (2*s))*s+(Real.exp (2*s)-1)/2)

theorem outlay_rate (P v : ℝ) (hr : 0 < r) (l : ℝ)
    (h : HasDerivAt H ((-2+2*l*(1/r))*H t) t) :
    HasDerivAt (outlay P v H)
      (P*v*(Real.exp (2*t)*l/r*H t*t + Real.exp (2*t)*H t/2 +
        2-Real.exp (2*t)-4*Real.exp (2*t)*t)) t := by
  have he := ((hasDerivAt_id' t).const_mul 2).exp
  have ha := (((he.mul h).mul (hasDerivAt_id' t)).div_const 2)
  have hb := ((he.const_mul 2).const_sub 2).mul (hasDerivAt_id' t)
  have hc := (he.sub_const 1).div_const 2
  apply (((ha.add hb).add hc).const_mul (P*v)).congr_deriv
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem outlay_value (v l : ℝ) (hr : 0 < r) (he : c*u=1) (ha : a=P*c*(1/r)) :
    P*v*(c*l/r*a*t + c*a/2 + 2-c-4*c*t) =
      r*(((c-4*((c-1)/2))*a*u+a^2/2)*v) - 4*c*r*(a*(t*u*v)) +
        2*l*(a^2*(t*(v/2))) := by
  have h : P*c = r*a := by rw [ha]; field_simp
  have h' : P = r*a*u := by rw [← h,mul_assoc,he,mul_one]
  calc
    _ = (P*c)*v*(l/r*a*t + a/2) + P*v*(2-c-4*c*t) := by ring
    _ = _ := by rw [h,h']; field_simp; ring

theorem outlay_cont (P v : ℝ) (h : ContinuousOn H (Icc 0 T)) :
    ContinuousOn (outlay P v H) (Icc 0 T) := by
  unfold outlay
  fun_prop

theorem outlay_init (P v : ℝ) (H : ℝ → ℝ) : outlay P v H 0 = 0 := by
  simp [outlay]

#print axioms outlay_rate
#print axioms outlay_value

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
