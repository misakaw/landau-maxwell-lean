module
public import Sharp.Veil29MeasureScaledJensen
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- The measure posterior Jensen estimate with only envelope integrability as
input. The bracket bound itself supplies the squared-integrability needed by
Cauchy--Schwarz. -/
theorem measure_weighted_scaled_bracket_sq_le_of_envelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p n δ : Ω → ℝ) (a : Ω → ℝ) (b : ℝ)
    (hp : Integrable p μ) (hpNon : 0 ≤ᵐ[μ] p)
    (hpMass : ∫ ω, p ω ∂μ = 1)
    (hq : AEStronglyMeasurable (fun ω =>
      δ ω * n ω * (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))) μ)
    (hTarget : Integrable (fun ω =>
      p ω * (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2))) μ)
    (ha0 : ∀ᵐ ω ∂μ, 0 ≤ a ω) (ha1 : ∀ᵐ ω ∂μ, a ω ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∫ ω, p ω * (δ ω * n ω *
      (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))) ∂μ)^2 ≤
      ∫ ω, p ω * (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2)) ∂μ := by
  let f : Ω → ℝ := fun ω =>
    δ ω * n ω * (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))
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
  have hq2 : Integrable (fun ω => p ω * f ω ^ 2) μ := by
    apply hTarget.mono'
    · exact hp.aestronglyMeasurable.mul (hq.pow 2)
    · filter_upwards [hpNon, hpoint] with ω hω hle
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hω (sq_nonneg _))]
      exact hle
  have hcs := weighted_integral_sq_le hq hp hpNon hq2
  rw [hpMass, one_mul] at hcs
  have hsecond : (∫ ω, p ω * f ω ^ 2 ∂μ) ≤
      ∫ ω, p ω * (δ ω ^ 2 * n ω ^ 2 * envelope (n ω ^ 2)) ∂μ :=
    integral_mono_ae hq2 hTarget hpoint
  simpa [f] using hcs.trans hsecond

end Veil29
end
end Landau.Sharp
