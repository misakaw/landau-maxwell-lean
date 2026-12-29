module
public import Sharp.Veil29PosteriorJensen
public import Sharp.Veil29Algebra
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- The finite posterior Jensen step extends to any probability measure on
labels. The pointwise bracket is bounded by the same scale envelope. -/
theorem measure_weighted_scaled_bracket_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p n δ : Ω → ℝ) (a : Ω → ℝ) (b : ℝ)
    (hp : Integrable p μ) (hpNon : 0 ≤ᵐ[μ] p)
    (hpMass : ∫ ω, p ω ∂μ = 1)
    (hq : AEStronglyMeasurable (fun ω =>
      δ ω * n ω * (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))) μ)
    (hq2 : Integrable (fun ω => p ω *
      (δ ω * n ω * (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1)))^2) μ)
    (htarget : Integrable (fun ω => p ω *
      (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2))) μ)
    (ha0 : ∀ᵐ ω ∂μ, 0 ≤ a ω) (ha1 : ∀ᵐ ω ∂μ, a ω ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∫ ω, p ω * (δ ω * n ω *
      (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))) ∂μ)^2 ≤
      ∫ ω, p ω * (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2)) ∂μ := by
  let f : Ω → ℝ := fun ω =>
    δ ω * n ω * (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))
  have hcs := weighted_integral_sq_le hq hp hpNon (by simpa [f] using hq2)
  rw [hpMass, one_mul] at hcs
  have hpoint : ∀ᵐ ω ∂μ, p ω * f ω ^ 2 ≤
      p ω * (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2)) := by
    filter_upwards [hpNon, ha0, ha1] with ω hω hωa0 hωa1
    have hbracket := scale_score_bracket_sq_le (n ω ^ 2) (a ω) b
      (sq_nonneg _) hωa0 hωa1 hb0 hb1
    have hmul := mul_le_mul_of_nonneg_left hbracket (sq_nonneg (δ ω * n ω))
    have hqbound : f ω ^ 2 ≤ δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2) := by
      dsimp [f]
      nlinarith [hmul]
    exact mul_le_mul_of_nonneg_left hqbound hω
  have hsecond : (∫ ω, p ω * f ω ^ 2 ∂μ) ≤
      ∫ ω, p ω * (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2)) ∂μ :=
    integral_mono_ae (by simpa [f] using hq2) htarget hpoint
  exact hcs.trans hsecond

end Veil29
end
end Landau.Sharp
