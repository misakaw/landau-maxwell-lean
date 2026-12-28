module
public import Sharp.Ray28Tag
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

namespace Ray

variable [NeZero d]

def change (μ : Measure (Space d)) (z v : Space d) (t : ℝ) (f : Scalar d) (r : ℝ) :=
  (expect μ (z+r • v) t f - expect μ (z+(-r) • v) t f)/2

omit [NeZero d] in
theorem odd_quad (z v q : Space d) (r : ℝ) :
    quad q (z+r • v) - quad q (z+(-r) • v) =
      r*(quad q (z+(1:ℝ) • v) - quad q (z+(-(1:ℝ)) • v)) := by
  simp only [quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem linear_quad (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 < t) (z v q : Space d) (r : ℝ) :
    change μ z v t (quad q) r = r * change μ z v t (quad q) 1 := by
  let X := Shift.clockRay E μ t z v
  have hy := ray_law E hd hs ht z v
  have hi (a : ℝ) : Mean E.P (expect μ (z+a • v) t (quad q)) (fun w => quad q (X a w)) :=
    (Mean.preserving (f:=quad q) ⟨(hr.tail _ _ ht).poly (quad_poly q),rfl⟩ (hy a))
  have hh := ((hi r).sub (hi (-r))).value
  have hb := (((hi 1).sub (hi (-1))).scale r).value
  unfold change
  rw [← mul_div_assoc,← hh,← hb]
  refine congrArg (· / 2) (integral_congr_ae (ae_of_all _ fun w => ?_))
  have he (a : ℝ) : X a w = X 0 w + a • Shift.clockRayVelocity E μ t v w := by
    simpa only [X,sub_zero,add_comm] using
      sub_eq_iff_eq_add.mp (Shift.clockRay_path E μ t z v 0 a w)
  change quad q (X r w) - quad q (X (-r) w) =
    r*(quad q (X 1 w) - quad q (X (-1) w))
  rw [he r,he (-r),he 1,he (-1)]
  exact odd_quad _ _ _ _

theorem action_deriv (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 ≤ t) (z v : Space d) (hf : Poly n f) :
    HasDerivAt (change μ z v t f) (action μ z v t f) 0 := by
  have ha : DifferentiableAt ℝ (fun a : ℝ => expect μ (z+a • v) t f) 0 := by
    rcases ht.eq_or_lt with h|h
    · subst t
      exact (action_zero μ z v hf).differentiableAt
    exact (action_pos E hd hs hr h z v hf).differentiableAt
  have hb := ha.hasDerivAt
  have hg := hb.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  apply ((hb.sub hg).div_const 2).congr_deriv
  unfold action
  ring

#print axioms linear_quad
#print axioms action_deriv

end Ray

end Dual

end
end Landau.Sharp
