module
public import Sharp.Veil29MeasureScore
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- A positive interpolated scale makes each one-dimensional Gaussian
component differentiable with respect to the path parameter. -/
theorem jointScaleComponent_hasDerivAt
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (q : ℝ) (ω : Ω)
    (hscale : 0 < jointScalePath σ τ q ω) :
    HasDerivAt (fun z => jointScaleComponent σ τ z x ω)
      (deriv (fun z => jointScaleComponent σ τ z x ω) q) q := by
  have hscale' : 0 < σ ω + q * (τ ω - σ ω) := by
    simpa [jointScalePath] using hscale
  have harg : 0 < Real.pi * (2 * (σ ω + q * (τ ω - σ ω)) ^ 2) := by positivity
  have hroot : 0 < Real.sqrt (Real.pi * (2 * (σ ω + q * (τ ω - σ ω)) ^ 2)) :=
    Real.sqrt_pos.mpr harg
  have hd : DifferentiableAt ℝ (fun z => jointScaleComponent σ τ z x ω) q := by
    unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
    fun_prop (disch := first | exact hscale' | exact hroot.ne' | exact harg.ne' | positivity)
  exact hd.hasDerivAt

/-- The component score integrand is differentiable along the scale path. -/
theorem jointScaleScoreComponent_hasDerivAt
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (q : ℝ) (ω : Ω)
    (hscale : 0 < jointScalePath σ τ q ω) :
    HasDerivAt (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2))
      (deriv (fun z => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) q) q := by
  have hscale' : 0 < σ ω + q * (τ ω - σ ω) := by
    simpa [jointScalePath] using hscale
  have harg : 0 < Real.pi * (2 * (σ ω + q * (τ ω - σ ω)) ^ 2) := by positivity
  have hroot : 0 < Real.sqrt (Real.pi * (2 * (σ ω + q * (τ ω - σ ω)) ^ 2)) :=
    Real.sqrt_pos.mpr harg
  have hd : DifferentiableAt ℝ (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2)) q := by
    unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
    fun_prop (disch := first | exact hscale' | exact hroot.ne' | exact harg.ne' | positivity)
  exact hd.hasDerivAt

end Veil29
end
end Landau.Sharp
