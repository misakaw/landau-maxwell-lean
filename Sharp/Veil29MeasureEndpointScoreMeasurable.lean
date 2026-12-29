module
public import Sharp.Veil29MeasureRootContinuity
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

private theorem measurable_at_zero {f : ℝ → Space 1 → ℝ}
    (hf : Measurable (fun p : Space 1 × ℝ => f p.2 p.1)) : Measurable (f 0) := by
  have hmap : Measurable (fun x : Space 1 => (x, (0:ℝ))) :=
    measurable_id.prodMk measurable_const
  exact hf.comp hmap

/-- Measurability of the comparison endpoint score as a function of x. -/
theorem jointScaleEndpointScore_measurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (τ : Ω → ℝ) (hτm : Measurable τ) :
    Measurable (fun x : Space 1 => jointScaleScore μ τ τ 0 x) := by
  have hscore := jointScaleScore_jointMeasurable (μ := μ) τ τ hτm hτm
  exact measurable_at_zero hscore

end Veil29
end
end Landau.Sharp
