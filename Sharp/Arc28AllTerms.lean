module
public import Sharp.Arc28SmoothTerms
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

open TiltMixed

variable {A B : ℝ → Fin n → Point2 → ℝ} {C : ℝ → Fin n → Point2 → Point2}
    {V W : ℝ → Fin n → Point2}

def spatial (w : Fin n → ℝ) (A B : ℝ → Fin n → Point2 → ℝ) (x : ℝ) :=
  grad (AngleMix.posterior w (A x) (B x))

theorem Regular.terms (h : Regular w (A x) (C x) (B x)) (V W : ℝ → Fin n → Point2) :
    Integrable (firstTerm w A W C x) ∧
    Integrable (secondTerm w A V C B x) ∧
    Integrable (thirdTerm w A V C B x) := by
  apply integrable_terms_of_polynomial_gaussian_bounds h.tail
    (fun i j => (h.score i j).bound) (fun i => (h.speed i).bound) h.pos
  · exact fun i => ((h.smooth i).mul (h.obs (W x i))).continuous.aestronglyMeasurable
  · exact fun i => ((h.smooth i).mul ((h.speed i).smooth.mul
      (h.obs (V x i)))).continuous.aestronglyMeasurable
  exact fun i => ((h.smooth i).mul ((h.speed i).smooth.mul
    (h.vel (V x)))).continuous.aestronglyMeasurable

theorem Regular.deriv_integrable (h : Regular w (A x) (C x) (B x)) (V W : ℝ → Fin n → Point2) :
    Integrable (scoreDerivativePointwise w A V W C B (spatial w A B) x) := by
  have hh := h.terms V W
  exact (hh.1.add hh.2.1).add (h.parts (V x)).1

theorem Regular.point_integrable (h : Regular w (A x) (C x) (B x)) (V : ℝ → Fin n → Point2) :
    Integrable (scorePointwise w A V C x) :=
  (h.terms V V).1

def DominatedAt (w : Fin n → ℝ) (A : ℝ → Fin n → Point2 → ℝ)
    (V W : ℝ → Fin n → Point2) (C : ℝ → Fin n → Point2 → Point2)
    (B : ℝ → Fin n → Point2 → ℝ) (x : ℝ) : Prop :=
  ∃ b : Point2 → ℝ, Integrable b ∧
    ∀ᶠ r in 𝓝 x, ∀ X, |scoreDerivativePointwise w A V W C B (spatial w A B) r X| ≤ b X

theorem differentiate (hr : ∀ᶠ r in 𝓝 x, Regular w (A r) (C r) (B r))
    (hp : ∀ᶠ r in 𝓝 x, ∀ X, HasDerivAt (fun q => scorePointwise w A V C q X)
      (scoreDerivativePointwise w A V W C B (spatial w A B) r X) r)
    (hb : DominatedAt w A V W C B x) :
    HasDerivAt (scoreRepresentation volume w A V C)
      (mixedScoreValue volume w A V W C B x) x := by
  obtain ⟨b,hb,hu⟩ := hb
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (hp.and hu)
  have hx := hr.self_of_nhds
  have hi := hx.terms V W
  have hj := hx.parts (V x)
  apply mixedScore_hasDeriv volume w A V W C B (spatial w A B) _ x
    EventuallyEq.rfl _ (fun X => (hx.pos X).pos.ne') _ hj.2
  · exact contDiff_coordinateGradient
      (post_smooth hx.pos hx.smooth (fun i => (hx.speed i).smooth))
  apply scoreRepresentation_hasDeriv_of_dominated volume w A V W C B (spatial w A B) x ε b hε
  · exact hr.mono fun r h => (h.point_integrable V).aestronglyMeasurable
  · exact hx.point_integrable V
  · exact (hx.deriv_integrable V W).aestronglyMeasurable
  · exact ae_of_all _ fun X _ hq => (hball hq).2 X
  · exact hb
  · exact ae_of_all _ fun X _ hq => (hball hq).1 X
  · exact hi.1
  · exact hi.2.1
  exact hj.1

#print axioms Regular.terms
#print axioms differentiate

end Bayes

end Arc

end
end Landau.Sharp
