module
public import Sharp.Axial
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace Landau.Sharp
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bound a cross moment by removing its common linear component. -/
theorem noise_projection (W S Z : E) {A d I K : ℝ} (ha : 0 < A)
    (hW : ‖W‖ ^ 2 = A) (hs : ⟪S, W⟫ = 1) (hz : ⟪Z, W⟫ = d)
    (hI : ‖S‖ ^ 2 ≤ I) (hK : ‖Z‖ ^ 2 ≤ K) :
    ⟪S, Z⟫ ≤ d / A + Real.sqrt ((K - d^2/A) * (I - 1/A)) := by
  have h₁ : ‖residual W S A 1‖ ^ 2 ≤ I - 1/A := by
    rw [residual_norm W S ha hW hs, one_pow]
    linarith only [hI]
  have h₂ : ‖residual W Z A d‖ ^ 2 ≤ K - d^2/A := by
    rw [residual_norm W Z ha hW hz]
    linarith only [hK]
  have h₃ := real_inner_le_norm (residual W S A 1) (residual W Z A d)
  rw [residual_inner W S Z ha hW hs hz, one_mul] at h₃
  have h₄ : ‖residual W S A 1‖ * ‖residual W Z A d‖ ≤
      Real.sqrt ((K - d^2/A) * (I - 1/A)) := by
    rw [mul_comm, Real.le_sqrt (by positivity)
      (mul_nonneg ((sq_nonneg _).trans h₂) ((sq_nonneg _).trans h₁)), mul_pow]
    exact mul_le_mul h₂ h₁ (sq_nonneg _) ((sq_nonneg _).trans h₂)
  linarith only [h₃, h₄]

/-- A square-completion fallback for boxes crossing the projection threshold. -/
theorem projection_fallback (v U : E) {R l : ℝ} (hl : 0 < l)
    (hU : ‖U‖ ^ 2 ≤ R) :
    ⟪v, U⟫ - l * ‖v‖ ^ 2 ≤ R / (4*l) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*l*‖v‖ - ‖U‖), hU,
    mul_le_mul_of_nonneg_left (real_inner_le_norm v U) hl.le]

#print axioms noise_projection
#print axioms projection_fallback
end Landau.Sharp
