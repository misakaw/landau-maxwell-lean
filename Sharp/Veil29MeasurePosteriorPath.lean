module
public import Sharp.Veil29MeasurePosteriorEnvelope
public import Sharp.Veil29MeasurePathBoundEnvelope
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

theorem jointScale_posterior_inv_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (q : ℝ)
    (x : Space 1) (c : ℝ) (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    Integrable (fun ω => jointScalePosteriorDensity μ σ τ q x ω /
      jointScalePath σ τ q ω ^ 2) μ := by
  let p : Ω → ℝ := jointScalePosteriorDensity μ σ τ q x
  let w : Ω → ℝ := jointScalePath σ τ q
  have hp : Integrable p μ := by
    dsimp [p]
    exact jointScalePosteriorDensity_integrable σ τ q x c hc hq0 hq1
      hσ hτ hσm hτm
  have hpm : Measurable p := by
    unfold p jointScalePosteriorDensity jointScaleComponent jointScalePath
      Landau.Velocity.gauss
    fun_prop
  have hwm : Measurable w := by
    unfold w jointScalePath
    fun_prop
  have hwpos : ∀ ω, 0 < w ω := by
    intro ω
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
      (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
  have hwSq : ∀ ω, c ≤ w ω ^ 2 := by
    intro ω
    have hlow := jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
    have hroot0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hw0 : 0 ≤ w ω := le_trans hroot0 hlow
    have hh := (sq_le_sq₀ hroot0 hw0).2 hlow
    rw [Real.sq_sqrt hc.le] at hh
    exact hh
  have hnon : 0 ≤ᵐ[μ] p := by
    dsimp [p]
    exact jointScalePosteriorDensity_nonneg σ τ q x c hc hq0 hq1
      hσ hτ hσm hτm
  have hpPoint : ∀ ω, 0 ≤ p ω := by
    intro ω
    have hpath : 0 < jointScalePath σ τ q ω :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
        (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
    have hD : 0 < jointScaleDensity μ σ τ q x :=
      jointScaleDensity_pos σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
    dsimp [p, jointScalePosteriorDensity]
    exact div_nonneg (gauss_pos x (sq_pos_of_pos hpath)).le hD.le
  have hdom : ∀ ω, ‖p ω / w ω ^ 2‖ ≤ p ω / c := by
    intro ω
    have hpn := hpPoint ω
    have hval : 0 ≤ p ω / w ω ^ 2 := div_nonneg hpn (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hval]
    exact div_le_div_of_nonneg_left hpn hc (hwSq ω)
  have htarget : Integrable (fun ω => p ω / c) μ := by
    simpa [div_eq_mul_inv, mul_comm] using hp.const_mul c⁻¹
  have hprod : Measurable (fun ω => p ω / w ω ^ 2) := by fun_prop
  have hmain : Integrable (fun ω => p ω / w ω ^ 2) μ :=
    htarget.mono' hprod.aestronglyMeasurable (ae_of_all _ hdom)
  simpa [p, w] using hmain

/-- Two arbitrary probability-law posterior mixtures satisfy the pathwise
score estimate with only an `L²` coupled-scale displacement hypothesis. -/
theorem jointScale_two_posterior_path_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (σ τ ρ η δ : Ω → ℝ) (q r : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hρ : ∀ ω, Real.sqrt c ≤ ρ ω)
    (hη : ∀ ω, Real.sqrt c ≤ η ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hρm : Measurable ρ) (hηm : Measurable η)
    (hδm : Measurable δ) (hδ2 : Integrable (fun ω => δ ω ^ 2) μ)
    (_hlink : ∀ ω, δ ω = jointScalePath ρ η r ω - jointScalePath σ τ q ω) :
    (∫ ω, jointScalePosteriorDensity μ σ τ q x ω *
      measurePathCoefficient μ
        (jointScalePosteriorDensity μ σ τ q x)
        (jointScalePosteriorDensity μ ρ η r x)
        (jointScalePath σ τ q) (jointScalePath ρ η r) δ (x 0) ω ∂μ)^2 ≤
      ∫ ω, jointScalePosteriorDensity μ σ τ q x ω *
        (δ ω ^ 2 / c ^ 2 *
          ((x 0 / jointScalePath σ τ q ω)^2 *
            envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ := by
  let p : Ω → ℝ := jointScalePosteriorDensity μ σ τ q x
  let z : Ω → ℝ := jointScalePosteriorDensity μ ρ η r x
  let w : Ω → ℝ := jointScalePath σ τ q
  let v : Ω → ℝ := jointScalePath ρ η r
  have hp : Integrable p μ := by
    dsimp [p]
    exact jointScalePosteriorDensity_integrable σ τ q x c hc hq0 hq1
      hσ hτ hσm hτm
  have hz : Integrable z μ := by
    dsimp [z]
    exact jointScalePosteriorDensity_integrable ρ η r x c hc hr0 hr1
      hρ hη hρm hηm
  have hpNon : 0 ≤ᵐ[μ] p := by
    dsimp [p]
    exact jointScalePosteriorDensity_nonneg σ τ q x c hc hq0 hq1
      hσ hτ hσm hτm
  have hzNon : 0 ≤ᵐ[μ] z := by
    dsimp [z]
    exact jointScalePosteriorDensity_nonneg ρ η r x c hc hr0 hr1
      hρ hη hρm hηm
  have hpMass : ∫ ω, p ω ∂μ = 1 := by
    dsimp [p]
    exact jointScalePosteriorDensity_mass σ τ q x c hc hq0 hq1
      hσ hτ hσm hτm
  have hzMass : ∫ ω, z ω ∂μ = 1 := by
    dsimp [z]
    exact jointScalePosteriorDensity_mass ρ η r x c hc hr0 hr1
      hρ hη hρm hηm
  have hw : ∀ ω, Real.sqrt c ≤ w ω := by
    intro ω
    exact jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
  have hv : ∀ ω, Real.sqrt c ≤ v ω := by
    intro ω
    exact jointScalePath_lower ρ η c r ω hr0 hr1 (hρ ω) (hη ω)
  have hpInv : Integrable (fun ω => p ω / w ω ^ 2) μ := by
    simpa [p, w] using jointScale_posterior_inv_integrable
      (μ := μ) σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  have hzInv : Integrable (fun ω => z ω / v ω ^ 2) μ := by
    simpa [z, v] using jointScale_posterior_inv_integrable
      (μ := μ) ρ η r x c hc hr0 hr1 hρ hη hρm hηm
  have hpMeas : Measurable p := by
    unfold p jointScalePosteriorDensity jointScaleComponent jointScalePath
      Landau.Velocity.gauss
    fun_prop
  have hzMeas : Measurable z := by
    unfold z jointScalePosteriorDensity jointScaleComponent jointScalePath
      Landau.Velocity.gauss
    fun_prop
  have hwMeas : Measurable w := by unfold w jointScalePath; fun_prop
  have hvMeas : Measurable v := by unfold v jointScalePath; fun_prop
  have hCoeffMeas : Measurable (measurePathCoefficient μ p z w v δ (x 0)) := by
    unfold measurePathCoefficient
    fun_prop
  have htarget := jointScale_posterior_envelope_integrable σ τ δ q x c hc
    hq0 hq1 hσ hτ hσm hτm hδm hδ2
  have hmain := measure_posterior_path_derivative_sq_le_of_envelope
    p z w v δ (x 0) c hc hp hz hpNon hzNon hpMass hzMass hw hv hpInv hzInv
    hCoeffMeas.aestronglyMeasurable htarget
  simpa [p, z, w, v] using hmain

end Veil29
end
end Landau.Sharp
