module
public import Sharp.TriBayes28UniformDomination
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

/-- Differentiate the finite-mixture score action once its component Gaussian
envelope and the three uniform polynomial estimates have been established.
The domination function itself is constructed by
`dominatedAt3_of_uniformBounds`; it is not an input to this theorem. -/
theorem scoreRepresentation_hasDeriv_of_uniformBounds3
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Point3 → ℝ) (V Vdot : ℝ → Fin n → Point3)
    (S : ℝ → Fin n → Point3 → Point3) (T : ℝ → Fin n → Point3 → ℝ)
    (l u t : ℝ)
    (hreg : ∀ᶠ q in 𝓝 t, Regular w (R q) (S q) (T q))
    (hp : ∀ᶠ q in 𝓝 t, ∀ X,
      HasDerivAt (fun r => scorePointwise3 w R V S r X)
        (scoreDerivativePointwise3 w R V Vdot S T
          (fun q X => grad3 (AngleMix.posterior w (R q) (T q)) X) q X) q)
    (hR : UniformGaussianEnvelope3 (Icc l u) R)
    (hA : UniformPolynomialBound3 (Icc l u)
      (fun q i X => dot3 (Vdot q i) (observedNegativeScore3 w (R q) (S q) X)) 3)
    (hB : UniformPolynomialBound3 (Icc l u)
      (fun q i X => T q i X * dot3 (V q i) (observedNegativeScore3 w (R q) (S q) X)) 3)
    (hC : UniformPolynomialBound3 (Icc l u)
      (fun q i X => dot3 (V q i)
        (grad3 (AngleMix.posterior w (R q) (T q)) X)) 3)
    (ht : t ∈ Ioo l u) :
    HasDerivAt (scoreRepresentation3 w R V S)
      (mixedScoreValue3 w R V Vdot S T t) t := by
  have hdom := dominatedAt3_of_uniformBounds w R V Vdot S T
    (fun q X => grad3 (AngleMix.posterior w (R q) (T q)) X) l u t
    hR hA hB hC ht
  exact Bayes.differentiate3 hreg hp hdom

/-- The same result after the second spatial integration by parts, in the
mixed-score form used for a Gaussian mixture action. -/
theorem gaussianAction_hasDeriv_of_uniformBounds3
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Point3 → ℝ) (V Vdot : ℝ → Fin n → Point3)
    (S : ℝ → Fin n → Point3 → Point3) (T : ℝ → Fin n → Point3 → ℝ)
    (H : ℝ → ℝ) (l u t : ℝ)
    (hRep : H =ᶠ[𝓝 t] scoreRepresentation3 w R V S)
    (hreg : ∀ᶠ q in 𝓝 t, Regular w (R q) (S q) (T q))
    (hp : ∀ᶠ q in 𝓝 t, ∀ X,
      HasDerivAt (fun r => scorePointwise3 w R V S r X)
        (scoreDerivativePointwise3 w R V Vdot S T
          (fun q X => grad3 (AngleMix.posterior w (R q) (T q)) X) q X) q)
    (hR : UniformGaussianEnvelope3 (Icc l u) R)
    (hA : UniformPolynomialBound3 (Icc l u)
      (fun q i X => dot3 (Vdot q i) (observedNegativeScore3 w (R q) (S q) X)) 3)
    (hB : UniformPolynomialBound3 (Icc l u)
      (fun q i X => T q i X * dot3 (V q i) (observedNegativeScore3 w (R q) (S q) X)) 3)
    (hC : UniformPolynomialBound3 (Icc l u)
      (fun q i X => dot3 (V q i)
        (grad3 (AngleMix.posterior w (R q) (T q)) X)) 3)
    (ht : t ∈ Ioo l u) :
    HasDerivAt H (mixedScoreValue3 w R V Vdot S T t) t := by
  have hDifferentiate := scoreRepresentation_hasDeriv_of_uniformBounds3
    w R V Vdot S T l u t hreg hp hR hA hB hC ht
  exact hDifferentiate.congr_of_eventuallyEq hRep

end TriBayes
end
end Landau.Sharp
