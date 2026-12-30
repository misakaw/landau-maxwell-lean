module
public import Sharp.TriGauss28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- This quadratic majorizes all four squared corner values on the unit square. -/
def envelope (x : ℝ) : ℝ := (x - 1)^2 + (3 * x - 16)^2 / 32

private theorem envelope_nonneg (x : ℝ) : 0 ≤ envelope x := by
  unfold envelope
  positivity

private theorem endpoint_bounds (x : ℝ) (hx : 0 ≤ x) :
    (3 - x)^2 ≤ envelope x ∧ (x - 1)^2 ≤ envelope x ∧
      4 ≤ envelope x := by
  unfold envelope
  constructor
  · nlinarith [sq_nonneg x]
  constructor
  · nlinarith [sq_nonneg (3 * x - 16)]
  · nlinarith [sq_nonneg (x - 80 / 41)]

/-- A convex-combination bound for the two Gaussian scale score coefficients.
The right side is the low-degree envelope whose standard-normal moment is
`423/32`. -/
theorem scale_score_bracket_sq_le (x a b : ℝ)
    (hx : 0 ≤ x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a * (3 - x) + b * (x - 1))^2 ≤ envelope x := by
  have henv := endpoint_bounds x hx
  let r := Real.sqrt (envelope x)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = envelope x := Real.sq_sqrt (envelope_nonneg x)
  have hA : |3 - x| ≤ r := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (3 - x), henv.1]
  have hB : |x - 1| ≤ r := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1), henv.2.1]
  have hC : |(3 - x) + (x - 1)| ≤ r := by
    have hsum : (3 - x) + (x - 1) = 2 := by ring
    rw [hsum, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [henv.2.2]
  have hlin : |a * (3 - x) + b * (x - 1)| ≤ r := by
    by_cases hA0 : 0 ≤ 3 - x
    · by_cases hB0 : 0 ≤ x - 1
      · rw [abs_le]
        constructor
        · nlinarith [ha0, hb0, hA0, hB0]
        · have hsumle : (3 - x) + (x - 1) ≤ r := by
            rw [← abs_of_nonneg (show 0 ≤ (3 - x) + (x - 1) by nlinarith)]
            exact hC
          nlinarith [ha1, hb1, hA0, hB0]
      · rw [abs_le]
        constructor
        · have hBge : -(r) ≤ x - 1 := (abs_le.mp hB).1
          nlinarith [ha1, hb0, hA0, hB0]
        · have hAge : 3 - x ≤ r := (abs_le.mp hA).2
          nlinarith [ha1, hb0, hA0, hB0]
    · by_cases hB0 : 0 ≤ x - 1
      · rw [abs_le]
        constructor
        · have hAge : -(r) ≤ 3 - x := (abs_le.mp hA).1
          nlinarith [ha0, hb1, hA0, hB0]
        · have hBge : x - 1 ≤ r := (abs_le.mp hB).2
          nlinarith [ha0, hb1, hA0, hB0]
      · rw [abs_le]
        constructor
        · have hsumge : -r ≤ (3 - x) + (x - 1) := by
            have := (abs_le.mp hC).1
            linarith
          nlinarith [ha0, hb0, hA0, hB0]
        · nlinarith [ha0, hb0, hA0, hB0]
  calc
    (a * (3 - x) + b * (x - 1))^2 =
        |a * (3 - x) + b * (x - 1)|^2 := by rw [sq_abs]
    _ ≤ r^2 := (sq_le_sq₀ (abs_nonneg _) hr0).2 hlin
    _ = envelope x := hr2

end Veil29
end
end Landau.Sharp
