module
public import Sharp.CenterTangent28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

/-- Algebraic identity for one distinguished axis and q other axes.
The angular part of Fisher information can only increase this bound. -/
theorem scalar {q u x R : ℝ} (hq : 0 < q) (hu : 0 < u) (hs : 0 < s)
    (hsu : s = 1-u) (hw : 0 < 1 - x*r) (hv : 0 < 1 + x/q*r) :
    s/u*((1+ -x*R)/(s*(1+ -x*r)) +
      q*((1+x/q*R)/(s*(1+x/q*r))) - (q+1)) =
      (q+1) + (1+1/q)*x^2*r*(r-R)/(u*(1-x*r)*(1+x/q*r)) := by
  have hv' : 0 < q + x*r := by
    have h := mul_pos hq hv
    rwa [show q*(1+x/q*r) = q+x*r by field_simp] at h
  have hw' : 0 < 1+ -x*r := by linarith only [hw]
  have hq' : 0 < r*x+q := by linarith only [hv']
  have hrv : 0 < x*r+q := by linarith only [hv']
  simp only [neg_mul,← sub_eq_add_neg]
  field_simp
  rw [hsu]
  ring

theorem conditions (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    0 < 1 - (1-b)*ratio d t ∧ 0 < 1 + (1-b)/order d*ratio d t := by
  have hr := ratio_range hd ht
  have hq := order_pos hd
  have hx := sub_nonneg.mpr hb.2
  have h0 := hr.1
  refine ⟨?_,by positivity⟩
  nlinarith only [hr.2,mul_nonneg hb.1 hr.1]

theorem scale_exp (t : ℝ) : Real.exp (2*t)-1 = scale t / Real.exp (-2*t) := by
  rw [scale,neg_mul,Real.exp_neg]
  have := Real.exp_pos (2*t)
  field_simp

#print axioms scalar

end Center

end
end Landau.Sharp
