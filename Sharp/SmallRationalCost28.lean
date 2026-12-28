module
public import Sharp.SmallRationalShape28
public import Sharp.AxisRational28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

def rationalCost (L c : ℝ) :=
  charge (2*L+4*c) (2*L+2*c)
    (c+7*L/4+L/4*Speed.rationalK (c/L)) (1/(L+2*c))

theorem rational_normalize {L : ℝ} (hL : 0 < L) (hr : 0 ≤ r) :
    2*rationalCost L (L*r) = curveCap r := by
  have hD := den_pos hr
  have hE : 0 < 1+2*r := by positivity
  have hC : 2*L+4*(L*r) = 2*L*(1+2*r) := by ring
  have hH : 2*L+2*(L*r) = 2*L*(1+r) := by ring
  have hI : 1/(L+2*(L*r))-1/(2*L+4*(L*r)) = 1/(2*L*(1+2*r)) := by
    rw [hC, show L+2*(L*r) = L*(1+2*r) by ring]
    field_simp
    ring
  have hV : L*r+7*L/4+L/4*Speed.rationalK (L*r/L) -
      (2*L+2*(L*r))^2/(2*L+4*(L*r)) =
      L*num r/(4*(1+2*r)*den r) := by
    rw [hC,hH,mul_div_cancel_left₀ _ hL.ne']
    have hx : Speed.rationalK r = (20*r+9)/den r := by
      unfold Speed.rationalK den
      ring
    rw [hx]
    field_simp
    unfold num den
    ring
  have hv : 0 ≤ num r/(2*den r) := by unfold num; positivity
  have hprod : (1/(2*L*(1+2*r)))*(L*num r/(4*(1+2*r)*den r)) =
      (num r/(2*den r))/(2*(1+2*r))^2 := by field_simp;ring
  unfold rationalCost charge curveCap
  rw [hI,hV,hC,hH,← Real.sqrt_mul (by positivity : 0 ≤ 1/(2*L*(1+2*r))),hprod,
    Real.sqrt_div hv,Real.sqrt_sq (by positivity)]
  field_simp

theorem rational_formula {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) :
    2*rationalCost L c = curveCap (c/L) := by
  simpa only [mul_div_cancel₀ _ hL.ne'] using rational_normalize hL (div_nonneg hc hL.le)

#print axioms rational_formula

end Small

end
end Landau.Sharp
