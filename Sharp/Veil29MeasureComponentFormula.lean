module
public import Sharp.Veil29MeasurePointwise
public import Sharp.Veil29ScaleDerivative
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

theorem jointScalePath_hasDerivAt
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (q : ℝ) (ω : Ω) :
    HasDerivAt (fun z => jointScalePath σ τ z ω) (τ ω - σ ω) q := by
  have hmul : HasDerivAt (fun z => z * (τ ω - σ ω)) (τ ω - σ ω) q := by
    simpa using (hasDerivAt_id q).mul_const (τ ω - σ ω)
  have hsum := (hasDerivAt_const q (σ ω)).add hmul
  convert hsum using 1
  · funext z
    simp [jointScalePath]
  · ring

theorem jointScaleComponent_hasDerivAt_formula
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (q : ℝ) (ω : Ω)
    (hscale : 0 < jointScalePath σ τ q ω) :
    HasDerivAt (fun z => jointScaleComponent σ τ z x ω)
      (jointScaleComponent σ τ q x ω *
        ((τ ω - σ ω) / jointScalePath σ τ q ω) *
          ((x 0 / jointScalePath σ τ q ω)^2 - 1)) q := by
  have h := scale_gauss_hasDerivAt
    (fun z => jointScalePath σ τ z ω) (τ ω - σ ω) q x
    (jointScalePath_hasDerivAt σ τ q ω) hscale
  convert h using 1
  · rfl
  · simp [jointScaleComponent]

theorem jointScaleScoreComponent_hasDerivAt_formula
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (q : ℝ) (ω : Ω)
    (hscale : 0 < jointScalePath σ τ q ω) :
    HasDerivAt (fun z => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2))
      (jointScaleComponent σ τ q x ω *
        (((τ ω - σ ω) / jointScalePath σ τ q ω) *
            ((x 0 / jointScalePath σ τ q ω)^2 - 1) *
            (-(x 0) / jointScalePath σ τ q ω ^ 2) +
          2 * (x 0) * (τ ω - σ ω) / jointScalePath σ τ q ω ^ 3)) q := by
  have hR := jointScaleComponent_hasDerivAt_formula σ τ x q ω hscale
  have hF := scale_score_hasDerivAt (fun z => jointScalePath σ τ z ω)
    (τ ω - σ ω) q x (jointScalePath_hasDerivAt σ τ q ω) hscale
  have hmul := hR.mul hF
  apply hmul.congr_deriv
  simp [jointScaleComponent]
  ring

end Veil29
end
end Landau.Sharp
