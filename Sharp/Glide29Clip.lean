module
public import Landau.BVLimit
public import Landau.Weighted
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}

variable {u v s x y z : ℝ}

theorem tail (hK : 0 < K) (hy : ¬ (|y| ≤ K ∧ |z| ≤ K)) :
    (y-z)^2 ≤ 4/K^2*(y^4+z^4) := by
  have hk : K^2 ≤ y^2+z^2 := by
    by_cases h : |y| ≤ K
    · have hh : K ≤ |z| := le_of_not_ge (fun hz => hy ⟨h,hz⟩)
      exact (pow_le_pow_left₀ hK.le hh 2).trans
        (by rw [sq_abs]; linarith only [sq_nonneg y])
    have hh := pow_le_pow_left₀ hK.le (le_of_not_ge h) 2
    rw [sq_abs] at hh
    linarith only [hh,sq_nonneg z]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hx : (y-z)^2 ≤ 2*(y^2+z^2) := by linarith only [sq_nonneg (y+z)]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg K),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ y^2+z^2 by positivity),sq_nonneg (y^2-z^2)]

/-- Comparison of quadratic losses for a common test value z.
Only the approximating score and test enter the fourth-order error. -/
theorem truncate (hK : 0 < K) (hu : 0 ≤ u) (hv : 0 ≤ v) (x y z : ℝ) :
    u*(y-z)^2 ≤ v*(x-z)^2 + 4*K*|u*y-v*x| + 2*K^2*|u-v| +
      4/K^2*(u*y^4+u*z^4) := by
  by_cases hl : |y| ≤ K ∧ |z| ≤ K
  · have hm : |2*(y-z)| ≤ 4*K := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [abs_sub y z,hl.1,hl.2]
    have hn : |z^2-y^2| ≤ 2*K^2 := by
      rw [abs_le]
      have hy := pow_le_pow_left₀ (abs_nonneg _) hl.1 2
      have hz := pow_le_pow_left₀ (abs_nonneg _) hl.2 2
      rw [sq_abs] at hy hz
      constructor <;> linarith only [hy,hz,sq_nonneg y,sq_nonneg z]
    have h₁ := (le_abs_self (2*(y-z)*(u*y-v*x))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _)))
    have h₂ := (le_abs_self ((z^2-y^2)*(u-v))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _)))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [h₁,h₂,mul_nonneg hv (sq_nonneg (x-y))]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (tail hK hl) hu).trans_eq (by ring)

#print axioms truncate

end Glide
end
end Landau.Sharp
