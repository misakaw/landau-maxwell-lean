module

public import Landau.Covariance

@[expose] public section

/-!
# Weak equation with the Maxwell kernel

The input is a family of finite measures. The test identity only uses
compactly supported smooth tests, both in velocity and in positive time.
No conservation law, continuity of moments, or PDE for smoothed data is
included. The density formulation is obtained by taking a measure with
the specified density on each time slice.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false

abbrev Curve (d : ℕ) := ℝ → Measure (Space d)

structure TimeTest (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  positive : tsupport η ⊆ Ioi 0

def weakIntegrand (F G η : ℝ → ℝ) (t : ℝ) := deriv η t * F t + η t * G t
def TimeEquation (F G : ℝ → ℝ) : Prop :=
  ∀ η : ℝ → ℝ, TimeTest η → Mean (volume.restrict (Ici (0:ℝ))) 0 (weakIntegrand F G η)

variable {d : ℕ}

def tensor (v : Space d) (i j : Fin d) :=
  ((if i = j then r2 v else 0) - v i * v j) / order d

def collisionKernel (φ : Space d → ℝ) (v w : Space d) :=
  (∑ i, ∑ j, tensor (v-w) i j * D i (D j φ) v) -
    2 * ∑ i, (v i-w i) * D i φ v

def pairing (μ : Measure (Space d)) (φ : Space d → ℝ) := ∫ v, φ v ∂μ

def collision (μ : Measure (Space d)) (φ : Space d → ℝ) :=
  ∫ p : Space d × Space d, collisionKernel φ p.1 p.2 ∂μ.prod μ

def mass (μ : Measure (Space d)) := μ.real univ

structure Weak (μ : Curve d) : Prop where
  dim : 2 ≤ d
  finite : ∀ t, 0 ≤ t → IsFiniteMeasure (μ t)
  second : ∀ t, 0 ≤ t → SecondMoments (μ t)
  bounded : ∀ b : ℝ, 0 ≤ b → ∃ C : ℝ, ∀ t ∈ Icc 0 b, (∫ v, r2 v ∂μ t) ≤ C
  cont : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => pairing (μ t) φ) (Ici 0)
  absolute : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t, 0 ≤ t → Integrable (fun p => collisionKernel φ p.1 p.2) ((μ t).prod (μ t))
  equation : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    TimeEquation (fun t => pairing (μ t) φ) (fun t => collision (μ t) φ)

end
end Landau.Velocity
