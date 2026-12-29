module
public import Sharp.Veil29WeightedCauchy
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- The squared form of weighted Cauchy--Schwarz for arbitrary label spaces. -/
theorem weighted_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hR : Integrable r μ)
    (hRnon : 0 ≤ᵐ[μ] r)
    (hRF2 : Integrable (fun x => r x * (f x)^2) μ) :
    (∫ x, r x * f x ∂μ)^2 ≤
      (∫ x, r x ∂μ) * (∫ x, r x * (f x)^2 ∂μ) := by
  have hcs := weighted_integral_cauchy_schwarz hf hR hRnon hRF2
  have hA : 0 ≤ ∫ x, r x ∂μ := integral_nonneg_of_ae hRnon
  have hB : 0 ≤ ∫ x, r x * (f x)^2 ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hRnon] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  have hroot : (Real.sqrt (∫ x, r x ∂μ) *
      Real.sqrt (∫ x, r x * (f x)^2 ∂μ))^2 =
      (∫ x, r x ∂μ) * (∫ x, r x * (f x)^2 ∂μ) := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have habs : |∫ x, r x * f x ∂μ|^2 =
      (∫ x, r x * f x ∂μ)^2 := sq_abs _
  calc
    (∫ x, r x * f x ∂μ)^2 = |∫ x, r x * f x ∂μ|^2 := habs.symm
    _ ≤ (Real.sqrt (∫ x, r x ∂μ) *
        Real.sqrt (∫ x, r x * (f x)^2 ∂μ))^2 :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hcs
    _ = (∫ x, r x ∂μ) * (∫ x, r x * (f x)^2 ∂μ) := hroot

#print axioms weighted_integral_sq_le

end Veil29
end
end Landau.Sharp
