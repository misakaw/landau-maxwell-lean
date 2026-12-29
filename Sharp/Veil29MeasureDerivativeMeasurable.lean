module
public import Sharp.Veil29MeasureComponentCalculus
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter Topology Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Measurability of a parameter derivative follows from measurable slices
and pointwise differentiability, by taking the measurable difference-quotient
limit. -/
theorem parameter_deriv_measurable
    {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ} (q : ℝ)
    (hMeas : ∀ z, Measurable (fun ω => F ω z))
    (hDiff : ∀ ω, DifferentiableAt ℝ (F ω) q) :
    Measurable (fun ω => deriv (F ω) q) := by
  have h (u : ℝ) : Measurable (fun ω => u⁻¹ * (F ω (q + u) - F ω q)) :=
    (measurable_const (a := u⁻¹)).mul ((hMeas (q + u)).sub (hMeas q))
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) h
  rw [tendsto_pi_nhds]
  intro ω
  simpa [smul_eq_mul] using (hDiff ω).hasDerivAt.tendsto_slope_zero

end Veil29
end
end Landau.Sharp
