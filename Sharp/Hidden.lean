module
public import Sharp.Axial
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace Landau.Sharp
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A projection on the span of U minimizes the remaining norm. -/
theorem residual_best (U W : E) (c : ℝ) {f : ℝ} (hf : 0 < f) (hU : ‖U‖ ^ 2 = f) :
    ‖residual U W f ⟪W, U⟫‖ ≤ ‖W - c • U‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [residual_norm U W hf hU rfl, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, hU]
  field_simp
  nlinarith only [sq_nonneg (f*c - ⟪W,U⟫)]

/-- Section 20. Compare the unobserved score with the score conditioned
on the angle. The constant e has norm one in the probability space. -/
theorem hidden_score (U W e : E) {f : ℝ} (hf : 0 < f)
    (hU : ‖U‖ ^ 2 = f) (he : ‖e‖ = 1) :
    ‖residual U W f ⟪W, U⟫‖ ≤
      ‖W - ⟪W, e⟫ • e‖ + |⟪W, e⟫| * Real.sqrt (‖U - ⟪U, e⟫ • e‖ ^ 2 / f) := by
  have hid : ‖residual U e f ⟪e, U⟫‖ =
      Real.sqrt (‖U - ⟪U, e⟫ • e‖ ^ 2 / f) := by
    have hsq : ‖residual U e f ⟪e, U⟫‖ ^ 2 = ‖U - ⟪U, e⟫ • e‖ ^ 2 / f := by
      rw [residual_norm U e hf hU rfl, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, he, hU, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm U e]
      field_simp
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hid]
  apply (residual_best U W (⟪W,e⟫ * (⟪e,U⟫ / f)) hf hU).trans
  have hv : W - (⟪W,e⟫ * (⟪e,U⟫ / f)) • U =
      W - ⟪W,e⟫ • e + ⟪W,e⟫ • residual U e f ⟪e,U⟫ := by
    rw [residual, smul_sub, mul_smul]
    abel
  rw [hv]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]

/-- Conditional variance comparison using the smaller of the two predictor errors.
Here x is t L² and q is the number of transverse coordinates. -/
theorem predictor_min {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    min (2*x + 2*x^2/q) (q/2) ≤ (1 + Real.sqrt 2)*x := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases le_total (2*x) ((Real.sqrt 2-1)*q) with h|h
  · apply (min_le_left _ _).trans
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h hx]
  apply (min_le_right _ _).trans
  have h0 : 0 ≤ Real.sqrt 2 + 1 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right h h0, congrArg (fun r : ℝ => r*q) hs]

#print axioms hidden_score
#print axioms predictor_min
end Landau.Sharp
