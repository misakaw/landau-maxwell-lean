module
public import Sharp.AngleMix28Posterior
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleMix

abbrev Point2 := Fin 2 → ℝ

/-- The Euclidean scalar product in the two coordinates used by the mixture. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ := ∑ j, u j * v j

/-- Coordinatewise differentiability of an observed scalar function on the plane. -/
def IsCoordinateGradient (f : Point2 → ℝ) (grad : Point2 → Fin 2 → ℝ) : Prop :=
  ∀ x j, HasDerivAt (fun y => f (Function.update x j y)) (grad x j) (x j)

/-- A finite-mixture joint expectation, written as an integral against its
unnormalized marginal density. -/
def mixIntegral {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : Fin n → Point2 → ℝ) (f : Fin n → Point2 → ℝ) : ℝ :=
  ∫ x, numerator w r f x ∂μ

/-- `p = -E[S | F]`, with the posterior defined by the finite Bayes formula. -/
def observedNegativeScore {n : ℕ} (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ) (s : ℝ) (x : Point2) : Fin 2 → ℝ :=
  fun j => -posterior w (r s) (fun i y => S s i y j) x

/-- `T_z = g · S` for a label-dependent velocity that is constant in the
observed spatial variable. -/
def velocityScore {n : ℕ} (g : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ) (s : ℝ) (i : Fin n)
    (x : Point2) : ℝ :=
  dot2 (g s i) (S s i x)

/-- The scalar integrand whose observation integral is `E[g · p]`. -/
def scorePointwise {n : ℕ} (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ) (g : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ) (s : ℝ) (x : Point2) : ℝ :=
  numerator w (r s)
    (fun i y => dot2 (g s i) (observedNegativeScore w r S s y)) x

/-- The pointwise derivative integrand, with its three terms kept separate for
explicit integrability checks. -/
def scoreDerivativePointwise {n : ℕ} (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ) (s : ℝ) (x : Point2) : ℝ :=
  numerator w (r s)
      (fun i y => dot2 (gHat s i) (observedNegativeScore w r S s y)) x
    + numerator w (r s)
      (fun i y => tScore s i y *
        dot2 (g s i) (observedNegativeScore w r S s y)) x
    + numerator w (r s)
      (fun i y => dot2 (g s i) (gradTScore s y)) x

/-- The score representation `E[g · p]` of the z derivative of `H_kin`. -/
def scoreRepresentation {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ) (g : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ) (s : ℝ) : ℝ :=
  mixIntegral μ w (r s)
    (fun i x => dot2 (g s i) (observedNegativeScore w r S s x))

/-- The expression obtained by differentiating the score representation under
the integral, before the spatial integration-by-parts step. -/
def differentiatedScore {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ) (s : ℝ) : ℝ :=
  mixIntegral μ w (r s)
      (fun i x => dot2 (gHat s i) (observedNegativeScore w r S s x))
    + mixIntegral μ w (r s)
      (fun i x => tScore s i x *
        dot2 (g s i) (observedNegativeScore w r S s x))
    + ∫ x, numerator w (r s)
        (fun i x => dot2 (g s i) (gradTScore s x)) x ∂μ

/-- Differentiate the score representation using Mathlib's local dominated
integral theorem. The pointwise derivative, local measurable family, and one
integrable envelope are explicit hypotheses; `hIntA`–`hIntC` justify splitting
the derivative integral into the three expectations used by the mixed-score
identity. -/
theorem scoreRepresentation_hasDeriv_of_dominated
    {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ) (s ε : ℝ)
    (bound : Point2 → ℝ) (hε : 0 < ε)
    (hMeas : ∀ᶠ q in 𝓝 s,
      AEStronglyMeasurable (fun x => scorePointwise w r g S q x) μ)
    (hFInt : Integrable (fun x => scorePointwise w r g S s x) μ)
    (hFDerivMeas : AEStronglyMeasurable
      (fun x => scoreDerivativePointwise w r g gHat S tScore gradTScore s x) μ)
    (hBound : ∀ᵐ x ∂μ, ∀ q ∈ Metric.ball s ε,
      |scoreDerivativePointwise w r g gHat S tScore gradTScore q x| ≤ bound x)
    (hBoundInt : Integrable bound μ)
    (hPointwise : ∀ᵐ x ∂μ, ∀ q ∈ Metric.ball s ε,
      HasDerivAt (fun q => scorePointwise w r g S q x)
        (scoreDerivativePointwise w r g gHat S tScore gradTScore q x) q)
    (hIntA : Integrable
      (fun x => numerator w (r s)
        (fun i y => dot2 (gHat s i) (observedNegativeScore w r S s y)) x) μ)
    (hIntB : Integrable
      (fun x => numerator w (r s)
        (fun i y => tScore s i y *
          dot2 (g s i) (observedNegativeScore w r S s y)) x) μ)
    (hIntC : Integrable
      (fun x => numerator w (r s)
        (fun i y => dot2 (g s i) (gradTScore s y)) x) μ) :
    HasDerivAt (scoreRepresentation μ w r g S)
      (differentiatedScore μ w r g gHat S tScore gradTScore s) s := by
  have hRaw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s ε) (x₀ := s) (Metric.ball_mem_nhds s hε)
    hMeas hFInt hFDerivMeas hBound hBoundInt hPointwise
  have hSplit :
      (∫ x, scoreDerivativePointwise w r g gHat S tScore gradTScore s x ∂μ) =
        differentiatedScore μ w r g gHat S tScore gradTScore s := by
    let A : Point2 → ℝ := fun x => numerator w (r s)
      (fun i y => dot2 (gHat s i) (observedNegativeScore w r S s y)) x
    let B : Point2 → ℝ := fun x => numerator w (r s)
      (fun i y => tScore s i y *
        dot2 (g s i) (observedNegativeScore w r S s y)) x
    let C : Point2 → ℝ := fun x => numerator w (r s)
      (fun i y => dot2 (g s i) (gradTScore s y)) x
    have hIA : Integrable A μ := by simpa [A] using hIntA
    have hIB : Integrable B μ := by simpa [B] using hIntB
    have hIC : Integrable C μ := by simpa [C] using hIntC
    change (∫ x, A x + B x + C x ∂μ) =
      (∫ x, A x ∂μ) + (∫ x, B x ∂μ) + (∫ x, C x ∂μ)
    calc
      (∫ x, A x + B x + C x ∂μ) =
          (∫ x, A x + B x ∂μ) + (∫ x, C x ∂μ) := by
            exact integral_add (hIA.add hIB) hIC
      _ = (∫ x, A x ∂μ) + (∫ x, B x ∂μ) + (∫ x, C x ∂μ) := by
            rw [integral_add hIA hIB]
  have hRaw' : HasDerivAt
      (fun q => ∫ x, scorePointwise w r g S q x ∂μ)
      (differentiatedScore μ w r g gHat S tScore gradTScore s) s :=
    hRaw.2.congr_deriv hSplit
  apply hRaw'.congr_of_eventuallyEq
  filter_upwards [] with q
  rfl

/-- The target mixed derivative, with the conditional `T_z` posterior kept
explicit in the `T_s` term. -/
def mixedScoreValue {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ) (s : ℝ) : ℝ :=
  mixIntegral μ w (r s)
      (fun i x => dot2 (gHat s i) (observedNegativeScore w r S s x))
    + mixIntegral μ w (r s)
      (fun i x => tScore s i x *
        dot2 (g s i) (observedNegativeScore w r S s x))
    + ∫ x, jointPosteriorProduct w (r s) (fun i y => tScore s i y)
        (fun i y => velocityScore g S s i y) x ∂μ

/-- Abstract finite-mixture mixed-score identity. `hRep` is the first spatial
integration by parts giving `H_z = E[g·p]`. `hDifferentiate` is exactly the
local differentiation-under-the-integral obligation (typically supplied by
Gaussian derivative bounds and dominated convergence). `hConditionalIBP` is
the second spatial integration by parts for the posterior mean of `T_s`;
the finite Bayes identity then turns its posterior-product term into
`E[T_s E[T_z | F]]`. These hypotheses are deliberately exposed so a Gaussian
instance must prove them rather than inherit an implicit regularity claim. -/
theorem mixedScore_hasDeriv
    {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ)
    (H_z : ℝ → ℝ) (s : ℝ)
    (hRep : H_z =ᶠ[𝓝 s] scoreRepresentation μ w r g S)
    (_hGrad : IsCoordinateGradient
      (fun x => posterior w (r s) (fun i y => tScore s i y) x)
      (gradTScore s))
    (hden : ∀ x, density w (r s) x ≠ 0)
    (hDifferentiate : HasDerivAt (scoreRepresentation μ w r g S)
      (differentiatedScore μ w r g gHat S tScore gradTScore s) s)
    (hConditionalIBP :
      (∫ x, numerator w (r s) (fun i x => dot2 (g s i) (gradTScore s x)) x ∂μ) =
        ∫ x, jointPosteriorProduct w (r s)
          (fun i x => velocityScore g S s i x)
          (fun i x => tScore s i x) x ∂μ) :
    HasDerivAt H_z (mixedScoreValue μ w r g gHat S tScore s) s := by
  have hComm :
      (∫ x, jointPosteriorProduct w (r s)
        (fun i x => velocityScore g S s i x)
        (fun i x => tScore s i x) x ∂μ) =
      ∫ x, jointPosteriorProduct w (r s)
        (fun i x => tScore s i x)
        (fun i x => velocityScore g S s i x) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact jointPosteriorProduct_comm w (r s)
      (fun i x => velocityScore g S s i x) (fun i x => tScore s i x) x (hden x)
  have hValue : differentiatedScore μ w r g gHat S tScore gradTScore s =
      mixedScoreValue μ w r g gHat S tScore s := by
    dsimp [differentiatedScore, mixedScoreValue]
    rw [hConditionalIBP, hComm]
  have hD : HasDerivAt (scoreRepresentation μ w r g S)
      (mixedScoreValue μ w r g gHat S tScore s) s :=
    hDifferentiate.congr_deriv hValue
  exact hD.congr_of_eventuallyEq hRep

#print axioms mixedScore_hasDeriv

end AngleMix

end
end Landau.Sharp
