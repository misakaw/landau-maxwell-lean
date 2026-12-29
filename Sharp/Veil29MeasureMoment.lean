module
public import Sharp.Veil29MeasureDensity
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- A square-integrable scale displacement is integrable on a finite label
space. This supplies the first-moment dominator used for differentiating a
mixture along its scale path. -/
theorem displacement_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (δ : Ω → ℝ)
    (hδm : AEStronglyMeasurable δ μ)
    (hδ2 : Integrable (fun ω => δ ω ^ 2) μ) : Integrable δ μ := by
  have htwo : MemLp δ 2 μ := (memLp_two_iff_integrable_sq hδm).2 hδ2
  exact memLp_one_iff_integrable.mp (htwo.mono_exponent one_le_two)

/-- The displacement between the two scales is integrable whenever its square
has finite expectation. -/
theorem jointScale_displacement_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (σ τ : Ω → ℝ)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (h2 : Integrable (fun ω => (τ ω - σ ω)^2) μ) :
    Integrable (fun ω => τ ω - σ ω) μ := by
  apply displacement_integrable
  · exact (hτm.sub hσm).aestronglyMeasurable
  · exact h2

end Veil29
end
end Landau.Sharp
