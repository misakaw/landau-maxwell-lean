module
public import Sharp.Veil29MeasureDerivativeMeasurable
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

theorem jointScaleComponent_measurable
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (q : ℝ) (x : Space 1) :
    Measurable (fun ω => jointScaleComponent σ τ q x ω) := by
  unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
  fun_prop

theorem jointScaleScoreComponent_measurable
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (q : ℝ) (x : Space 1) :
    Measurable (fun ω => jointScaleComponent σ τ q x ω *
      (-(x 0) / jointScalePath σ τ q ω ^ 2)) := by
  unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
  fun_prop

theorem jointScaleComponent_deriv_measurable
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (q : ℝ) (x : Space 1)
    (hscale : ∀ ω, 0 < jointScalePath σ τ q ω) :
    Measurable (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω) q) := by
  apply parameter_deriv_measurable q
  · exact fun z => jointScaleComponent_measurable σ τ hσm hτm z x
  · intro ω
    exact (jointScaleComponent_hasDerivAt σ τ x q ω (hscale ω)).differentiableAt

theorem jointScaleScoreComponent_deriv_measurable
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (q : ℝ) (x : Space 1)
    (hscale : ∀ ω, 0 < jointScalePath σ τ q ω) :
    Measurable (fun ω => deriv (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2)) q) := by
  apply parameter_deriv_measurable q
  · exact fun z => jointScaleScoreComponent_measurable σ τ hσm hτm z x
  · intro ω
    exact (jointScaleScoreComponent_hasDerivAt σ τ x q ω (hscale ω)).differentiableAt

end Veil29
end
end Landau.Sharp
