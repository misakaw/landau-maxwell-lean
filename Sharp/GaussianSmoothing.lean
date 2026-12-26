module
public import Sharp.FourierBridge
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped NNReal
open ProbabilityTheory

/-- The smoothing density is the Gaussian of variance c. -/
theorem gaussian_smoothing {c : ℝ≥0} (hc : c ≠ 0) :
    SmoothNoise (gaussianPDFReal 0 c) (Real.sqrt (2 * Real.pi * c))⁻¹ := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hc)
  refine ⟨measurable_gaussianPDFReal _ _, fun x =>
    ⟨gaussianPDFReal_pos _ _ x hc, ?_⟩, integrable_gaussianPDFReal _ _,
    integral_gaussianPDFReal_eq_one _ hc, ?_⟩
  · unfold gaussianPDFReal
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  · have hi := integrable_rpow_mul_exp_neg_mul_sq
      (show 0 < (1 : ℝ) / (2 * (c:ℝ)) by positivity) (show (-1:ℝ) < 2 by norm_num)
    refine (hi.const_mul (Real.sqrt (2 * Real.pi * c))⁻¹).congr (ae_of_all _ fun x => ?_)
    simp only [gaussianPDFReal, sub_zero, Real.rpow_two]
    rw [show -(1 / (2 * (c:ℝ))) * x ^ 2 = -x ^ 2 / (2 * c) by ring]
    ring


end
end Landau.Sharp
