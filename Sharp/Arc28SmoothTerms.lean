module
public import Sharp.Arc28Pointwise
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

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

structure Regular (w : Fin n → ℝ) (R : Fin n → Point2 → ℝ)
    (S : Fin n → Point2 → Point2) (T : Fin n → Point2 → ℝ) : Prop where
  pos : ∀ X, TiltMixed.Positive w R X
  smooth : ∀ i, ContDiff ℝ ∞ (R i)
  tail : ∀ i, HasGaussianEnvelope (R i)
  score : ∀ i j, Fields.Linear (fun X => S i X j)
  speed : ∀ i, Fields.Quadratic (T i)
  gradient : ∀ i j X, D j (R i) X = -(R i X*S i X j)

theorem smooth_dot {f : Point2 → Point2} (hf : ∀ j, ContDiff ℝ ∞ (fun X => f X j))
    (V : Point2) : ContDiff ℝ ∞ (fun X => dot2 V (f X)) :=
  ContDiff.sum fun j _ => contDiff_const.mul (hf j)

theorem Regular.sum (h : Regular w R S T) {f : Fin n → Point2 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (numerator w R f) :=
  ContDiff.sum fun i _ => (contDiff_const.mul (h.smooth i)).mul (hf i)

theorem Regular.obs (h : Regular w R S T) (V : Point2) :
    ContDiff ℝ ∞ (fun X => dot2 V (fun j => -posterior w R (fun i Z => S i Z j) X)) :=
  smooth_dot (fun j => (post_smooth h.pos h.smooth (fun i => (h.score i j).smooth)).neg) V

theorem Regular.vel (h : Regular w R S T) (V : Fin n → Point2) :
    ContDiff ℝ ∞ (posterior w R (fun i X => dot2 (V i) (S i X))) :=
  post_smooth h.pos h.smooth (fun i => smooth_dot (fun j => (h.score i j).smooth) _)

theorem Regular.gr (h : Regular w R S T) (V : Point2) :
    ContDiff ℝ ∞ (fun X => dot2 V (grad (posterior w R T) X)) :=
  smooth_dot (fun j => smooth_D j (post_smooth h.pos h.smooth (fun i => (h.speed i).smooth))) V

theorem Regular.parts (h : Regular w R S T) (V : Fin n → Point2) :
    Integrable (numerator w R (fun i X => dot2 (V i) (grad (posterior w R T) X))) ∧
    (∫ X, numerator w R (fun i Z => dot2 (V i) (grad (posterior w R T) Z)) X) =
      ∫ X, jointPosteriorProduct w R (fun i Z => dot2 (V i) (S i Z)) T X :=
  ibp h.pos h.smooth (fun i => (h.speed i).smooth) h.gradient h.tail
    (fun i j => (h.score i j).bound) (fun i => (h.speed i).bound)
    (fun i => (h.speed i).deriv_growth) V

#print axioms Regular.parts
#print axioms Regular.gr

end Bayes

end Arc

end
end Landau.Sharp
