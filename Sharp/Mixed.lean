module
public import Sharp.Axial

@[expose] public section
namespace Landau.Sharp
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a fixed observation, e denotes the constant function one in the
conditional L² space. This is the square in the mixed derivative formula. -/
theorem mixed_square (e g S : E) (he : ‖e‖ = 1) :
    ‖⟪g,S⟫ • e - ⟪S,e⟫ • g‖ ^ 2 =
      (⟪g,S⟫ - ⟪g,e⟫ * ⟪S,e⟫)^2 + (‖g‖^2 - ⟪g,e⟫^2) * ⟪S,e⟫^2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm g e, he, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem mixed_multiplier (e g S : E) (he : ‖e‖ = 1) :
    ‖⟪g,S⟫ • e - ⟪S,e⟫ • g‖ ^ 2 ≤ ‖g‖ ^ 2 * ‖S‖ ^ 2 := by
  have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have h := abs_real_inner_le_norm (residual e g 1 ⟪g,e⟫) (residual e S 1 ⟪S,e⟫)
  have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [sq_abs, mul_pow, residual_inner e g S zero_lt_one h1 rfl rfl,
    residual_norm e g zero_lt_one h1 rfl, residual_norm e S zero_lt_one h1 rfl,
    div_one, div_one, div_one] at hh
  rw [mixed_square e g S he]
  linarith only [hh, mul_nonneg (sq_nonneg ⟪g,e⟫) (sq_nonneg ‖S‖)]

#print axioms mixed_multiplier
end Landau.Sharp
