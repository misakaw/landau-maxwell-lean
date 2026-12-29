module
public import Sharp.Veil29MeasureDensityDerivative
public import Sharp.Veil29MeasureComponentMeasurable
public import Sharp.Veil29MeasureDerivativeBounds
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Topology Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

private theorem ball_scale_lower
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (q ε c : ℝ) (ω : Ω) (_hq0 : 0 < q) (_hq1 : q < 1)
    (hε : 0 < ε) (hε0 : ε ≤ q / 2) (hε1 : ε ≤ (1-q) / 2)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω) :
    ∀ z ∈ Metric.ball q ε, Real.sqrt c ≤ jointScalePath σ τ z ω := by
  intro z hz
  have hd : |z-q| < ε := by simpa [Real.dist_eq] using hz
  have hz0 : 0 ≤ z := by
    have h := abs_lt.mp hd
    linarith [_hq0, hε0, hε]
  have hz1 : z ≤ 1 := by
    have h := abs_lt.mp hd
    linarith [_hq1, hε1, hε]
  exact jointScalePath_lower σ τ c z ω hz0 hz1 (hσ ω) (hτ ω)

/-- Local differentiation of the actual mixture density, with domination
deduced from an `L²` scale displacement moment. -/
theorem jointScaleDensity_hasDerivAt_of_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (x : Space 1) (q ε c : ℝ)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hε0 : ε ≤ q/2) (hε1 : ε ≤ (1-q)/2)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδ2 : Integrable (fun ω => (τ ω - σ ω)^2) μ) :
    Integrable (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω) q) μ ∧
      HasDerivAt (fun z => jointScaleDensity μ σ τ z x)
        (∫ ω, deriv (fun z => jointScaleComponent σ τ z x ω) q ∂μ) q := by
  let δ : Ω → ℝ := fun ω => τ ω - σ ω
  let C : ℝ := (Real.sqrt (Real.pi * (2*c)))⁻¹ *
    (1 / Real.sqrt c * ((x 0)^2 / c + 1))
  have hδm : Measurable δ := hτm.sub hσm
  have hδint : Integrable δ μ := jointScale_displacement_integrable σ τ
    hσm hτm hδ2
  have hscale : ∀ ω, Real.sqrt c ≤ jointScalePath σ τ q ω :=
    fun ω => jointScalePath_lower σ τ c q ω (le_of_lt hq0) (le_of_lt hq1)
      (hσ ω) (hτ ω)
  have hball : ∀ ω, ∀ z ∈ Metric.ball q ε,
      Real.sqrt c ≤ jointScalePath σ τ z ω := by
    intro ω
    exact ball_scale_lower σ τ q ε c ω hq0 hq1 hε hε0 hε1 hσ hτ
  have hmeas : ∀ z ∈ Metric.ball q ε,
      AEStronglyMeasurable (fun ω => jointScaleComponent σ τ z x ω) μ := by
    intro z hz
    exact (jointScaleComponent_measurable σ τ hσm hτm z x).aestronglyMeasurable
  have hFint : Integrable (jointScaleComponent σ τ q x) μ :=
    jointScaleComponent_integrable σ τ q x c hc (le_of_lt hq0) (le_of_lt hq1)
      hσ hτ hσm hτm
  have hFderivMeas : AEStronglyMeasurable
      (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω) q) μ :=
    (jointScaleComponent_deriv_measurable σ τ hσm hτm q x
      (fun ω => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hscale ω))).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      ‖deriv (fun u => jointScaleComponent σ τ u x ω) z‖ ≤ C * |δ ω| := by
    filter_upwards [] with ω
    intro z hz
    have h := jointScaleComponent_deriv_bound σ τ x c q ε ω hc
      (hball ω) z hz
    simpa [C, δ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  have hboundInt : Integrable (fun ω => C * |δ ω|) μ := by
    simpa [δ, Real.norm_eq_abs] using hδint.norm.const_mul C
  have hpoint : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      HasDerivAt (fun u => jointScaleComponent σ τ u x ω)
        (deriv (fun u => jointScaleComponent σ τ u x ω) z) z := by
    filter_upwards [] with ω
    intro z hz
    exact jointScaleComponent_hasDerivAt σ τ x z ω
      (lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hball ω z hz))
  exact jointScaleDensity_hasDerivAt_of_dominated σ τ x q ε
    (fun ω => C * |δ ω|) hε hmeas hFint hFderivMeas hbound hboundInt hpoint

/-- The same local differentiation theorem for the score numerator. -/
theorem jointScaleScoreNumerator_hasDerivAt_of_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (x : Space 1) (q ε c : ℝ)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hε0 : ε ≤ q/2) (hε1 : ε ≤ (1-q)/2)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδ2 : Integrable (fun ω => (τ ω - σ ω)^2) μ) :
    Integrable (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2)) q) μ ∧
      HasDerivAt (fun z => jointScaleScoreNumerator μ σ τ z x)
        (∫ ω, deriv (fun z => jointScaleComponent σ τ z x ω *
          (-(x 0) / jointScalePath σ τ z ω ^ 2)) q ∂μ) q := by
  let δ : Ω → ℝ := fun ω => τ ω - σ ω
  let C : ℝ := (Real.sqrt (Real.pi * (2*c)))⁻¹ *
    (|x 0| / (Real.sqrt c)^3 * ((x 0)^2 / c + 3))
  have hδm : Measurable δ := hτm.sub hσm
  have hδint : Integrable δ μ := jointScale_displacement_integrable σ τ
    hσm hτm hδ2
  have hscale : ∀ ω, Real.sqrt c ≤ jointScalePath σ τ q ω :=
    fun ω => jointScalePath_lower σ τ c q ω (le_of_lt hq0) (le_of_lt hq1)
      (hσ ω) (hτ ω)
  have hball : ∀ ω, ∀ z ∈ Metric.ball q ε,
      Real.sqrt c ≤ jointScalePath σ τ z ω := by
    intro ω
    exact ball_scale_lower σ τ q ε c ω hq0 hq1 hε hε0 hε1 hσ hτ
  have hmeas : ∀ z ∈ Metric.ball q ε,
      AEStronglyMeasurable (fun ω => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) μ := by
    intro z hz
    exact (jointScaleScoreComponent_measurable σ τ hσm hτm z x).aestronglyMeasurable
  have hFint : Integrable (fun ω => jointScaleComponent σ τ q x ω *
      (-(x 0) / jointScalePath σ τ q ω ^ 2)) μ :=
    jointScaleScoreNumerator_integrable σ τ q x c hc (le_of_lt hq0)
      (le_of_lt hq1) hσ hτ hσm hτm
  have hFderivMeas : AEStronglyMeasurable
      (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) q) μ :=
    (jointScaleScoreComponent_deriv_measurable σ τ hσm hτm q x
      (fun ω => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hscale ω))).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      ‖deriv (fun u => jointScaleComponent σ τ u x ω *
        (-(x 0) / jointScalePath σ τ u ω ^ 2)) z‖ ≤ C * |δ ω| := by
    filter_upwards [] with ω
    intro z hz
    have hx : (fun _ : Fin 1 => x 0) = x := by
      funext i
      fin_cases i
      rfl
    have h := jointScaleScoreComponent_deriv_bound σ τ (x 0) c q ε ω hc
      (hball ω) z hz
    simpa [hx, C, δ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  have hboundInt : Integrable (fun ω => C * |δ ω|) μ := by
    simpa [δ, Real.norm_eq_abs] using hδint.norm.const_mul C
  have hpoint : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball q ε,
      HasDerivAt (fun u => jointScaleComponent σ τ u x ω *
        (-(x 0) / jointScalePath σ τ u ω ^ 2))
        (deriv (fun u => jointScaleComponent σ τ u x ω *
          (-(x 0) / jointScalePath σ τ u ω ^ 2)) z) z := by
    filter_upwards [] with ω
    intro z hz
    exact jointScaleScoreComponent_hasDerivAt σ τ x z ω
      (lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hball ω z hz))
  exact jointScaleScoreNumerator_hasDerivAt_of_dominated σ τ x q ε
    (fun ω => C * |δ ω|) hε hmeas hFint hFderivMeas hbound hboundInt hpoint

end Veil29
end
end Landau.Sharp
