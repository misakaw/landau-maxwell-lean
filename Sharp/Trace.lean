module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Landau.Sharp
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A score observed through a projection gives a reflection of the original score. -/
theorem reflection_sq (P S : E) (h : ⟪P, S⟫ = ‖P‖ ^ 2) :
    ‖(2 : ℝ) • P - S‖ ^ 2 = ‖S‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, h, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem projection_sq (P S D : E) (h : ⟪P, S⟫ = ‖P‖ ^ 2) :
    4 * ⟪P, D⟫ = ‖S + D‖ ^ 2 - ‖(2 : ℝ) • P - S - D‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, reflection_sq P S h,
    inner_sub_left, real_inner_smul_left]
  ring

/-- Translate the comparison square by twice the additive Gaussian. -/
theorem translate_sq (S W Z R : E) (h : ⟪W, R⟫ = 0) :
    ‖S + (W + Z + R)‖ ^ 2 =
      ‖S - W + Z + R‖ ^ 2 + 4 * (⟪W, S⟫ + ⟪W, Z⟫) := by
  have h₁ : S + (W + Z + R) = W + (S + Z + R) := by abel
  have h₂ : S - W + Z + R = S + Z + R - W := by abel
  rw [h₁, h₂, norm_add_sq_real, norm_sub_sq_real, real_inner_comm W (S + Z + R),
    inner_add_right, inner_add_right, h]
  ring

/-- Transverse trace identity in the real Hilbert space of random vectors.
Here P is the observed score, S the conditional score, W the additive
Gaussian, Z = 2u BS, and dQ denotes the expected trace of the derivative. -/
theorem transverse_trace (P S W Z R F : E) (s u q dQ : ℝ) (hu : 0 < u)
    (hp : ⟪P, S⟫ = ‖P‖ ^ 2) (hf : ⟪P, F⟫ = q) (hw : ⟪W, S⟫ = q)
    (hz : ⟪W, Z⟫ = u * dQ) (hr : ⟪W, R⟫ = 0) (hm : ⟪S - W + Z, R⟫ = 0) :
    ⟪P, (s / u) • (W + Z + R - F)⟫ =
      s * dQ + s / (4 * u) * (‖S - W + Z‖ ^ 2 + ‖R‖ ^ 2) -
      s / (4 * u) * ‖(2 : ℝ) • P - S - (W + Z + R)‖ ^ 2 := by
  have h := projection_sq P S (W + Z + R) hp
  rw [translate_sq S W Z R hr, norm_add_sq_real (S - W + Z) R, hm, hw, hz] at h
  rw [real_inner_smul_right, inner_sub_right, hf]
  field_simp
  linear_combination s * h

#print axioms transverse_trace
end Landau.Sharp
