module

public import Sharp.Trace

@[expose] public section
namespace Landau.Sharp
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal residual of Y after fitting the predictor F. -/
noncomputable def residual (F Y : E) (X a : ℝ) := Y - (a / X) • F

theorem residual_inner (F Y Z : E) {X a b : ℝ} (hx : 0 < X)
    (hF : ‖F‖ ^ 2 = X) (hY : ⟪Y, F⟫ = a) (hZ : ⟪Z, F⟫ = b) :
    ⟪residual F Y X a, residual F Z X b⟫ = ⟪Y, Z⟫ - a * b / X := by
  unfold residual
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm Z F, hF, hY, hZ]
  field_simp
  ring

theorem residual_norm (F Y : E) {X a : ℝ} (hx : 0 < X)
    (hF : ‖F‖ ^ 2 = X) (hY : ⟪Y, F⟫ = a) :
    ‖residual F Y X a‖ ^ 2 = ‖Y‖ ^ 2 - a ^ 2 / X := by
  simpa only [real_inner_self_eq_norm_sq, sq] using residual_inner F Y Y hx hF hY hY

theorem residual_reflection (F P S : E) {X : ℝ} (hx : 0 < X)
    (hF : ‖F‖ ^ 2 = X) (hP : ⟪P, F⟫ = 1) (hS : ⟪S, F⟫ = 1)
    (hp : ⟪P, S⟫ = ‖P‖ ^ 2) :
    ‖(2 : ℝ) • residual F P X 1 - residual F S X 1‖ = ‖residual F S X 1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply reflection_sq
  rw [residual_inner F P S hx hF hP hS, residual_norm F P hx hF hP, hp, sq (1:ℝ)]

/-- Splitting off the linear score exactly recovers the scalar penalty. -/
theorem axial_split (F P U : E) {X a : ℝ} (l : ℝ) (hx : 0 < X)
    (hF : ‖F‖ ^ 2 = X) (hP : ⟪P, F⟫ = 1) (hU : ⟪U, F⟫ = a) :
    ⟪P, U⟫ - l * ‖P‖ ^ 2 = (a - l) / X +
      (⟪residual F P X 1, residual F U X a⟫ - l * ‖residual F P X 1‖ ^ 2) := by
  rw [residual_inner F P U hx hF hP hU, residual_norm F P hx hF hP]
  ring

#print axioms residual_reflection
#print axioms axial_split
end Landau.Sharp
