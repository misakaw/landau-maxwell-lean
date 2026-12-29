module
public import Sharp.Veil29MeasureRootPath
public import Sharp.Veil29MeasurePosteriorPath
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- At every interior interpolation point, the derivative of the square-root
score is controlled by the Gaussian displacement envelope. -/
theorem jointScaleRootScorePath_deriv_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (x : Space 1) (q ε c : ℝ)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hε0 : ε ≤ q/2) (hε1 : ε ≤ (1-q)/2)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδ2 : Integrable (fun ω => (τ ω - σ ω)^2) μ) :
    (deriv (fun z => jointScaleRootScorePath μ σ τ x
      (jointScaleScore μ τ τ 0 x) z) q)^2 ≤
      jointScaleDensity μ σ τ q x *
        ∫ ω, jointScalePosteriorDensity μ σ τ q x ω *
          ((τ ω - σ ω)^2 / c^2 *
            ((x 0 / jointScalePath σ τ q ω)^2 *
              envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ := by
  let p : Ω → ℝ := jointScalePosteriorDensity μ σ τ q x
  let z : Ω → ℝ := jointScalePosteriorDensity μ τ τ 0 x
  let w : Ω → ℝ := jointScalePath σ τ q
  let v : Ω → ℝ := jointScalePath τ τ 0
  let δ : Ω → ℝ := fun ω => τ ω - σ ω
  have hp : Integrable p μ := by
    dsimp [p]
    exact jointScalePosteriorDensity_integrable σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hz : Integrable z μ := by
    dsimp [z]
    exact jointScalePosteriorDensity_integrable τ τ 0 x c hc
      (by norm_num) (by norm_num) hτ hτ hτm hτm
  have hpNon : 0 ≤ᵐ[μ] p := by
    dsimp [p]
    exact jointScalePosteriorDensity_nonneg σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hzNon : 0 ≤ᵐ[μ] z := by
    dsimp [z]
    exact jointScalePosteriorDensity_nonneg τ τ 0 x c hc
      (by norm_num) (by norm_num) hτ hτ hτm hτm
  have hpMass : ∫ ω, p ω ∂μ = 1 := by
    dsimp [p]
    exact jointScalePosteriorDensity_mass σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hzMass : ∫ ω, z ω ∂μ = 1 := by
    dsimp [z]
    exact jointScalePosteriorDensity_mass τ τ 0 x c hc
      (by norm_num) (by norm_num) hτ hτ hτm hτm
  have hw : ∀ ω, Real.sqrt c ≤ w ω := by
    intro ω
    exact jointScalePath_lower σ τ c q ω (le_of_lt hq0) (le_of_lt hq1)
      (hσ ω) (hτ ω)
  have hv : ∀ ω, Real.sqrt c ≤ v ω := by
    intro ω
    simpa [v, jointScalePath] using hτ ω
  have hpInv : Integrable (fun ω => p ω / w ω ^ 2) μ := by
    simpa [p, w] using jointScale_posterior_inv_integrable
      (μ := μ) σ τ q x c hc (le_of_lt hq0) (le_of_lt hq1)
      hσ hτ hσm hτm
  have hzInv : Integrable (fun ω => z ω / v ω ^ 2) μ := by
    simpa [z, v] using jointScale_posterior_inv_integrable
      (μ := μ) τ τ 0 x c hc (by norm_num) (by norm_num)
      hτ hτ hτm hτm
  have hδm : Measurable δ := by
    dsimp [δ]
    exact hτm.sub hσm
  have hδ2' : Integrable (fun ω => δ ω ^ 2) μ := by
    simpa [δ] using hδ2
  have htarget := jointScale_posterior_envelope_integrable
    σ τ δ q x c hc (le_of_lt hq0) (le_of_lt hq1) hσ hτ
    hσm hτm hδm hδ2'
  have hpMeas : Measurable p := by
    unfold p jointScalePosteriorDensity jointScaleComponent jointScalePath
      Landau.Velocity.gauss
    fun_prop
  have hzMeas : Measurable z := by
    unfold z jointScalePosteriorDensity jointScaleComponent jointScalePath
      Landau.Velocity.gauss
    fun_prop
  have hwMeas : Measurable w := by
    unfold w jointScalePath
    fun_prop
  have hvMeas : Measurable v := by
    unfold v jointScalePath
    fun_prop
  have hCoeffMeas : Measurable (measurePathCoefficient μ p z w v δ (x 0)) := by
    unfold measurePathCoefficient
    fun_prop
  have hbound := measure_posterior_path_derivative_sq_le_of_envelope
    p z w v δ (x 0) c hc hp hz hpNon hzNon hpMass hzMass hw hv hpInv hzInv
    hCoeffMeas.aestronglyMeasurable htarget
  have hroot := jointScaleRootScorePath_deriv_eq_posterior
    (μ := μ) σ τ x q ε c hc hq0 hq1 hε hε0 hε1
    hσ hτ hσm hτm hδ2
  have hderiv := hroot.deriv
  rw [hderiv]
  dsimp [p, δ] at hbound ⊢
  rw [mul_pow, Real.sq_sqrt (le_of_lt (jointScaleDensity_pos σ τ q x c hc
    (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm))]
  exact mul_le_mul_of_nonneg_left hbound
    (le_of_lt (jointScaleDensity_pos σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm))

end Veil29
end
end Landau.Sharp
