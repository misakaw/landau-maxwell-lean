module
public import Sharp.Veil29MeasureRootCalculus
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Root-density score path for a general mixing measure, with a frozen
reference score. -/
def jointScaleRootScorePath {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ τ : Ω → ℝ) (x : Space 1) (reference q : ℝ) : ℝ :=
  Real.sqrt (jointScaleDensity μ σ τ q x) *
    (jointScaleScore μ σ τ q x - reference)

/-- Once the density and score-numerator derivatives are justified under the
label integral, the root-density score path has the quotient-rule derivative. -/
theorem jointScaleRootScorePath_hasDerivAt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ τ : Ω → ℝ) (x : Space 1) (reference q dD dN : ℝ)
    (hD : HasDerivAt (fun z => jointScaleDensity μ σ τ z x) dD q)
    (hN : HasDerivAt (fun z => jointScaleScoreNumerator μ σ τ z x) dN q)
    (hpos : 0 < jointScaleDensity μ σ τ q x) :
    HasDerivAt (fun z => jointScaleRootScorePath μ σ τ x reference z)
      ((dD / (2 * Real.sqrt (jointScaleDensity μ σ τ q x))) *
          (jointScaleScore μ σ τ q x - reference) +
        Real.sqrt (jointScaleDensity μ σ τ q x) *
          ((dN * jointScaleDensity μ σ τ q x -
            jointScaleScoreNumerator μ σ τ q x * dD) /
              jointScaleDensity μ σ τ q x ^ 2)) q := by
  have h := joint_root_score_hasDerivAt
    (fun z => jointScaleDensity μ σ τ z x)
    (fun z => jointScaleScoreNumerator μ σ τ z x)
    reference q dD dN hD hN hpos
  simpa [jointScaleRootScorePath, jointScaleScore] using h

end Veil29
end
end Landau.Sharp
