module
public import Sharp.Criterion

@[expose] public section
namespace Landau.Sharp
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The projected bound is homogeneous with different powers for a variance
and a cross moment. Both branches are covered. -/
theorem projection_scale {b : ℝ} (hb : 0 < b) (R J c l : ℝ) :
    projectionBound (b^2*R) J (b*c) (b*l) = b * projectionBound R J c l := by
  have h : b^2 * R ≥ 2 * (b*l) * (b*c) ↔ R ≥ 2*l*c := by
    rw [show 2 * (b*l) * (b*c) = b^2 * (2*l*c) by ring]
    exact mul_le_mul_iff_right₀ (by positivity : 0 < b^2)
  unfold projectionBound
  simp only [h]
  split
  · rw [show J * (b^2*R - 2*(b*l)*(b*c) + (b*l)^2*J) =
      b^2 * (J*(R-2*l*c+l^2*J)) by ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    ring
  by_cases he : l = 0
  · simp [he]
  field_simp

/-- The scaled projection inequality allows the penalty to be rounded down
to a nonnegative lower bound, as done in the two interval charts. -/
theorem chart_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v t y : E) {b R J c k l : ℝ} (hb : 0 < b) (hk : 0 ≤ k) (hl : b*k ≤ l)
    (ht : ‖t‖ ^ 2 ≤ J) (hy : ‖y‖ ^ 2 ≤ b^2 * R) (hc : ⟪t,y⟫ ≤ b*c)
    (hv : ‖(2:ℝ) • v - t‖ = ‖t‖) :
    (⟪v,y⟫ - l * ‖v‖ ^ 2)/b ≤ projectionBound R J c k := by
  have h := projection_bound ((sq_nonneg _).trans hy) ((sq_nonneg _).trans ht)
    (mul_nonneg hb.le hk) ht hy hc hv
  rw [projection_scale hb] at h
  rw [div_le_iff₀ hb, mul_comm (projectionBound _ _ _ _)]
  linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)]

/-- Use square completion whenever an interval straddles the branch condition. -/
theorem chart_fallback {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) {b R k l : ℝ} (hb : 0 < b) (hk : 0 < k) (hl : b*k ≤ l)
    (hy : ‖y‖ ^ 2 ≤ b^2 * R) :
    (⟪v,y⟫ - l * ‖v‖ ^ 2)/b ≤ R / (4*k) := by
  have h := projection_fallback v y (mul_pos hb hk) hy
  rw [show b^2 * R / (4*(b*k)) = R/(4*k)*b by field_simp] at h
  rw [div_le_iff₀ hb]
  linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)]

#print axioms projection_scale
#print axioms chart_projection
#print axioms chart_fallback
end Landau.Sharp
