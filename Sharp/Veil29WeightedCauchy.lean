module
public import Sharp.PositiveInformation
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Cauchy--Schwarz for an arbitrary nonnegative mixing density. This is the
measure-theoretic form of the posterior Jensen step used for finite labels. -/
theorem weighted_integral_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hR : Integrable r μ)
    (hRnon : 0 ≤ᵐ[μ] r)
    (hRF2 : Integrable (fun x => r x * (f x)^2) μ) :
    |∫ x, r x * f x ∂μ| ≤
      Real.sqrt (∫ x, r x ∂μ) *
        Real.sqrt (∫ x, r x * (f x)^2 ∂μ) := by
  let u : Ω → ℝ := fun x => Real.sqrt (r x)
  let v : Ω → ℝ := fun x => Real.sqrt (r x) * f x
  have hu : AEStronglyMeasurable u μ := by
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      hR.aestronglyMeasurable
  have hv : AEStronglyMeasurable v μ := hu.mul hf
  have huSq : (fun x => u x ^ 2) =ᵐ[μ] r := by
    filter_upwards [hRnon] with x hx
    dsimp [u]
    exact Real.sq_sqrt hx
  have hvSq : (fun x => v x ^ 2) =ᵐ[μ] (fun x => r x * (f x)^2) := by
    filter_upwards [hRnon] with x hx
    dsimp [v, u]
    rw [mul_pow, Real.sq_sqrt hx]
  have huI : Integrable (fun x => u x ^ 2) μ := hR.congr huSq.symm
  have hvI : Integrable (fun x => v x ^ 2) μ := hRF2.congr hvSq.symm
  have huLp : MemLp u 2 μ := (memLp_two_iff_integrable_sq hu).2 huI
  have hvLp : MemLp v 2 μ := (memLp_two_iff_integrable_sq hv).2 hvI
  have hC := integral_mul_cauchy_schwarz huLp hvLp
  have hmul : (fun x => u x * v x) =ᵐ[μ] (fun x => r x * f x) := by
    filter_upwards [hRnon] with x hx
    dsimp [u, v]
    calc
      Real.sqrt (r x) * (Real.sqrt (r x) * f x) =
          Real.sqrt (r x) * Real.sqrt (r x) * f x := by ring
      _ =
          (Real.sqrt (r x))^2 * f x := by ring
      _ = r x * f x := by rw [Real.sq_sqrt hx]
  have hC' : |∫ x, r x * f x ∂μ| ≤
      Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
    rw [← integral_congr_ae hmul]
    exact hC
  have huval : (∫ x, u x ^ 2 ∂μ) = ∫ x, r x ∂μ := integral_congr_ae huSq
  have hvval : (∫ x, v x ^ 2 ∂μ) = ∫ x, r x * (f x)^2 ∂μ := integral_congr_ae hvSq
  rw [huval, hvval] at hC'
  exact hC'

#print axioms weighted_integral_cauchy_schwarz

end Veil29
end
end Landau.Sharp
