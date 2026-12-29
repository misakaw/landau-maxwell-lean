module
public import Sharp.Veil29MeasureScore
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter Topology Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Differentiate the true mixture density under an arbitrary finite label
measure. The local integrable domination is the only analytic input. -/
theorem jointScaleDensity_hasDerivAt_of_dominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (σ τ : Ω → ℝ) (x : Space 1) (q ε : ℝ) (bound : Ω → ℝ)
    (hε : 0 < ε)
    (hMeas : ∀ z ∈ Metric.ball q ε,
      AEStronglyMeasurable (fun ω => jointScaleComponent σ τ z x ω) μ)
    (hFInt : Integrable (jointScaleComponent σ τ q x) μ)
    (hFDerivMeas : AEStronglyMeasurable
      (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω) q) μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      ‖deriv (fun u => jointScaleComponent σ τ u x ω) z‖ ≤ bound ω)
    (hBoundInt : Integrable bound μ)
    (hPointwise : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      HasDerivAt (fun u => jointScaleComponent σ τ u x ω)
        (deriv (fun u => jointScaleComponent σ τ u x ω) z) z) :
    Integrable (fun ω => deriv (fun u => jointScaleComponent σ τ u x ω) q) μ ∧
      HasDerivAt (fun z => jointScaleDensity μ σ τ z x)
        (∫ ω, deriv (fun u => jointScaleComponent σ τ u x ω) q ∂μ) q := by
  have hMeas' : ∀ᶠ z in 𝓝 q,
      AEStronglyMeasurable (fun ω => jointScaleComponent σ τ z x ω) μ := by
    filter_upwards [Metric.ball_mem_nhds q hε] with z hz
    exact hMeas z hz
  have hRaw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball q ε) (x₀ := q) (Metric.ball_mem_nhds q hε)
    (F := fun z ω => jointScaleComponent σ τ z x ω)
    (F' := fun z ω => deriv (fun u => jointScaleComponent σ τ u x ω) z)
    (bound := bound) hMeas' hFInt hFDerivMeas hBound hBoundInt hPointwise
  refine ⟨hRaw.1, ?_⟩
  simpa [jointScaleDensity] using hRaw.2

/-- Differentiate the score numerator under the same arbitrary label measure. -/
theorem jointScaleScoreNumerator_hasDerivAt_of_dominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (σ τ : Ω → ℝ) (x : Space 1) (q ε : ℝ) (bound : Ω → ℝ)
    (hε : 0 < ε)
    (hMeas : ∀ z ∈ Metric.ball q ε,
      AEStronglyMeasurable (fun ω => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) μ)
    (hFInt : Integrable (fun ω => jointScaleComponent σ τ q x ω *
      (-(x 0) / jointScalePath σ τ q ω ^ 2)) μ)
    (hFDerivMeas : AEStronglyMeasurable
      (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) q) μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      ‖deriv (fun u => jointScaleComponent σ τ u x ω *
        (-(x 0) / jointScalePath σ τ u ω ^ 2)) z‖ ≤ bound ω)
    (hBoundInt : Integrable bound μ)
    (hPointwise : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      HasDerivAt (fun u => jointScaleComponent σ τ u x ω *
        (-(x 0) / jointScalePath σ τ u ω ^ 2))
        (deriv (fun u => jointScaleComponent σ τ u x ω *
          (-(x 0) / jointScalePath σ τ u ω ^ 2)) z) z) :
    Integrable (fun ω => deriv (fun u => jointScaleComponent σ τ u x ω *
      (-(x 0) / jointScalePath σ τ u ω ^ 2)) q) μ ∧
      HasDerivAt (fun z => jointScaleScoreNumerator μ σ τ z x)
        (∫ ω, deriv (fun u => jointScaleComponent σ τ u x ω *
          (-(x 0) / jointScalePath σ τ u ω ^ 2)) q ∂μ) q := by
  have hMeas' : ∀ᶠ z in 𝓝 q,
      AEStronglyMeasurable (fun ω => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) μ := by
    filter_upwards [Metric.ball_mem_nhds q hε] with z hz
    exact hMeas z hz
  have hRaw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball q ε) (x₀ := q) (Metric.ball_mem_nhds q hε)
    (F := fun z ω => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2))
    (F' := fun z ω => deriv (fun u => jointScaleComponent σ τ u x ω *
      (-(x 0) / jointScalePath σ τ u ω ^ 2)) z)
    (bound := bound) hMeas' hFInt hFDerivMeas hBound hBoundInt hPointwise
  refine ⟨hRaw.1, ?_⟩
  simpa [jointScaleScoreNumerator] using hRaw.2

end Veil29
end
end Landau.Sharp
