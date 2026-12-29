module
public import Sharp.Flex29UniformDomination
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

/-- Differentiate the finite-mixture score action once its component Gaussian
envelope and the three uniform polynomial estimates have been established.
The domination function itself is constructed by
`dominatedAt3_of_uniformBounds`; it is not an input to this theorem. -/
theorem scoreRepresentation_hasDeriv_of_uniformBoundsD
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Space d → ℝ) (V Vdot : ℝ → Fin n → Space d)
    (S : ℝ → Fin n → Space d → Space d) (T : ℝ → Fin n → Space d → ℝ)
    (l u t : ℝ)
    (hreg : ∀ᶠ q in 𝓝 t, Regular w (R q) (S q) (T q))
    (hp : ∀ᶠ q in 𝓝 t, ∀ X,
      HasDerivAt (fun r => scorePointwiseD w R V S r X)
        (scoreDerivativePointwiseD w R V Vdot S T
          (fun q X => gradD (AngleMix.posterior w (R q) (T q)) X) q X) q)
    (hR : UniformGaussianEnvelopeD (Icc l u) R)
    (hA : UniformPolynomialBoundD (Icc l u)
      (fun q i X => dotD (Vdot q i) (observedNegativeScoreD w (R q) (S q) X)) 3)
    (hB : UniformPolynomialBoundD (Icc l u)
      (fun q i X => T q i X * dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) 3)
    (hC : UniformPolynomialBoundD (Icc l u)
      (fun q i X => dotD (V q i)
        (gradD (AngleMix.posterior w (R q) (T q)) X)) 3)
    (ht : t ∈ Ioo l u) :
    HasDerivAt (scoreRepresentationD w R V S)
      (mixedScoreValueD w R V Vdot S T t) t := by
  have hdom := dominatedAt3_of_uniformBounds w R V Vdot S T
    (fun q X => gradD (AngleMix.posterior w (R q) (T q)) X) l u t
    hR hA hB hC ht
  exact Bayes.differentiateD hreg hp hdom

/-- The same result after the second spatial integration by parts, in the
mixed-score form used for a Gaussian mixture action. -/
theorem gaussianAction_hasDeriv_of_uniformBoundsD
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Space d → ℝ) (V Vdot : ℝ → Fin n → Space d)
    (S : ℝ → Fin n → Space d → Space d) (T : ℝ → Fin n → Space d → ℝ)
    (H : ℝ → ℝ) (l u t : ℝ)
    (hRep : H =ᶠ[𝓝 t] scoreRepresentationD w R V S)
    (hreg : ∀ᶠ q in 𝓝 t, Regular w (R q) (S q) (T q))
    (hp : ∀ᶠ q in 𝓝 t, ∀ X,
      HasDerivAt (fun r => scorePointwiseD w R V S r X)
        (scoreDerivativePointwiseD w R V Vdot S T
          (fun q X => gradD (AngleMix.posterior w (R q) (T q)) X) q X) q)
    (hR : UniformGaussianEnvelopeD (Icc l u) R)
    (hA : UniformPolynomialBoundD (Icc l u)
      (fun q i X => dotD (Vdot q i) (observedNegativeScoreD w (R q) (S q) X)) 3)
    (hB : UniformPolynomialBoundD (Icc l u)
      (fun q i X => T q i X * dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) 3)
    (hC : UniformPolynomialBoundD (Icc l u)
      (fun q i X => dotD (V q i)
        (gradD (AngleMix.posterior w (R q) (T q)) X)) 3)
    (ht : t ∈ Ioo l u) :
    HasDerivAt H (mixedScoreValueD w R V Vdot S T t) t := by
  have hDifferentiate := scoreRepresentation_hasDeriv_of_uniformBoundsD
    w R V Vdot S T l u t hreg hp hR hA hB hC ht
  exact hDifferentiate.congr_of_eventuallyEq hRep

end Flex
end
end Landau.Sharp
