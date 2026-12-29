module
public import Sharp.Veil29WeightedSquare
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Jensen's quadratic posterior bound for an arbitrary label measure. -/
theorem posterior_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hR : Integrable r μ)
    (hRnon : 0 ≤ᵐ[μ] r)
    (hRF2 : Integrable (fun x => r x * (f x)^2) μ)
    (hmass : 0 < ∫ x, r x ∂μ) :
    ((∫ x, r x * f x ∂μ) / (∫ x, r x ∂μ))^2 ≤
      (∫ x, r x * (f x)^2 ∂μ) / (∫ x, r x ∂μ) := by
  have hcs := weighted_integral_sq_le hf hR hRnon hRF2
  field_simp [ne_of_gt hmass]
  nlinarith [hcs]

end Veil29
end
end Landau.Sharp
