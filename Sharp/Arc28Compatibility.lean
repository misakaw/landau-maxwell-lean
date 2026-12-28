module
public import Sharp.Arc28Central
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Fields

variable {F G : Point2 → ℝ} {k : ℕ}

variable {P : ℝ → Sym} {Y : ℝ → Point2}

theorem log_derivative (hp : (P x).Pos) (hs : TensorSmooth x P)
    (hy : DifferentiableAt ℝ Y x) (X : Point2) :
    HasDerivAt (fun t => Real.log ((P t).normal (Y t) X))
      ((P x).logSpeed (tensorDot P x) (Y x) (deriv Y x) X) x := by
  have hh := normal_hasDerivAt_logSpeed P Y (tensorDot P x) (deriv Y x)
    x X hs.tensor (hasDerivAt_pi.mp hy.hasDerivAt) hp
  have hn := (hp.normal_pos (Y x) X).ne'
  apply (hh.log hn).congr_deriv
  field_simp

/-- Both functions are quadratic in the observation. The centered
difference is exact, so no exchange of two limits is needed. -/
theorem score_derivative (hp : (P x).Pos) (hs : TensorSmooth x P)
    (hy : DifferentiableAt ℝ Y x) (X : Point2) (j : Fin 2) :
    HasDerivAt (fun t => (P t).score (Y t) X j)
      (-(D j ((P x).logSpeed (tensorDot P x) (Y x) (deriv Y x)) X)) x := by
  have h := log_derivative hp hs hy
  rw [(quadratic_speed _ _ _ _).deriv]
  apply (((((h (X+e j)).sub (h (X-e j))).div_const 2)).neg).congr_of_eventuallyEq
  filter_upwards [hs.eventually_pos hp] with t ht
  exact score_difference ht (Y t) X j

#print axioms log_derivative
#print axioms score_derivative

end Fields

end Arc

end
end Landau.Sharp
