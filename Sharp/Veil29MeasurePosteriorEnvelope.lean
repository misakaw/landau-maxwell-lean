module
public import Sharp.Veil29MeasurePosteriorDensity
public import Sharp.Veil29MeasureEnvelopeIntegrable
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- The posterior Gaussian mixture has the displacement envelope needed by
the pathwise Jensen estimate, provided the coupled scale displacement is in
`L²`. -/
theorem jointScale_posterior_envelope_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ δ : Ω → ℝ) (q : ℝ)
    (x : Space 1) (c : ℝ) (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδm : Measurable δ)
    (hδ2 : Integrable (fun ω => δ ω ^ 2) μ) :
    Integrable (fun ω =>
      jointScalePosteriorDensity μ σ τ q x ω *
        (δ ω ^ 2 / c ^ 2 *
          ((x 0 / jointScalePath σ τ q ω)^2 *
            envelope ((x 0 / jointScalePath σ τ q ω)^2)))) μ := by
  let p : Ω → ℝ := jointScalePosteriorDensity μ σ τ q x
  let w : Ω → ℝ := jointScalePath σ τ q
  let P : ℝ := (Real.sqrt (Real.pi * (2*c)))⁻¹ /
    jointScaleDensity μ σ τ q x
  have hpm : Measurable p := by
    unfold p jointScalePosteriorDensity jointScaleComponent jointScalePath
      Landau.Velocity.gauss
    fun_prop
  have hwm : Measurable w := by
    unfold w jointScalePath
    fun_prop
  have hp0' : ∀ ω, 0 ≤ p ω := by
    intro ω
    have hpath : 0 < jointScalePath σ τ q ω :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
        (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
    have hD : 0 < jointScaleDensity μ σ τ q x :=
      jointScaleDensity_pos σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
    dsimp [p, jointScalePosteriorDensity]
    exact div_nonneg (gauss_pos x (sq_pos_of_pos hpath)).le hD.le
  have hpBound : ∀ ω, p ω ≤ P := by
    intro ω
    simpa [p, P] using jointScalePosteriorDensity_le
      (μ := μ) σ τ q x c hc hq0 hq1 hσ hτ hσm hτm ω
  have hw : ∀ ω, Real.sqrt c ≤ w ω := by
    intro ω
    exact jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
  have hmain := measure_path_envelope_integrable p w δ (x 0) c P hc
    hpm hwm hδm hp0' hpBound hw hδ2
  simpa [p, w] using hmain

end Veil29
end
end Landau.Sharp
