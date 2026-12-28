module
public import Sharp.AxisRational28Pointwise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Speed

def rationalAnti2 (r : ℝ) :=
  1-2*r*(10*r+12)/(10*r^2+12*r+3) +
    (2*r/(10*r^2+12*r+3)^2)*(r*(10*r+12)^2/2)

def rationalAnti3 (r : ℝ) :=
  40*r/(3*(10*r^2+12*r+3)) +
    (2*r/(10*r^2+12*r+3)^2)*
      ((10*r+12)^2-20*r*(10*r+12))/3

def rationalAnti4 (r : ℝ) :=
  (2*r/(10*r^2+12*r+3)^2)*(100*r-20*(10*r+12))/4

def rationalAnti5 (r : ℝ) :=
  (2*r/(10*r^2+12*r+3)^2)*100/5

def rationalAnti (r x : ℝ) :=
  (x^2*rationalAnti2 r+x^3*rationalAnti3 r)+
    (x^4*rationalAnti4 r+x^5*rationalAnti5 r)

theorem rationalQ_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in (0:ℝ)..1, 2*x*rationalQ r x)=rationalK r := by
  have hD : 10*r^2+12*r+3 ≠ 0 := ne_of_gt (rationalG_den_pos hr)
  have hfint : IntervalIntegrable (fun x : ℝ => 2*x*rationalQ r x) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold rationalQ rationalG; fun_prop) _ _
  have hderiv (x : ℝ) : HasDerivAt (rationalAnti r)
      (2*x*rationalQ r x) x := by
    have h2 := ((hasDerivAt_id' x).pow 2).mul_const (rationalAnti2 r)
    have h3 := ((hasDerivAt_id' x).pow 3).mul_const (rationalAnti3 r)
    have h4 := ((hasDerivAt_id' x).pow 4).mul_const (rationalAnti4 r)
    have h5 := ((hasDerivAt_id' x).pow 5).mul_const (rationalAnti5 r)
    have hp := (h2.add h3).add (h4.add h5)
    unfold rationalAnti rationalQ rationalG
    refine hp.congr_deriv ?_
    unfold rationalAnti2 rationalAnti3 rationalAnti4 rationalAnti5
    field_simp [hD]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hfint]
  unfold rationalAnti rationalK rationalAnti2 rationalAnti3 rationalAnti4 rationalAnti5
  simp
  field_simp [hD]
  ring

#print axioms rationalQ_integral

end Speed
end
end Landau.Sharp
