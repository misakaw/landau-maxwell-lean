module
public import Sharp.Trace29Remainder

@[expose] public section
namespace Landau.Sharp.Trace29

/-- The anisotropic interpolation scale is at most the trace threshold
when the excess mass is bounded by the base scale. -/
theorem beta_upper_of_excess {q : ℕ} (hq : 0 < q)
    (j y D β : ℝ) (hj : j * (q : ℝ) = 1) (hj0 : 0 ≤ j)
    (hD : D ≤ y) (hβ : β = y + j * D) :
    β ≤ ((q : ℝ) + 1) * y / (q : ℝ) := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hmul : j * D ≤ j * y := mul_le_mul_of_nonneg_left hD hj0
  have hjval : j = 1 / (q : ℝ) := by
    field_simp
    nlinarith [hj]
  rw [hβ]
  calc
    y + j * D ≤ y + j * y := by nlinarith [hmul]
    _ = ((q : ℝ) + 1) * y / (q : ℝ) := by
      rw [hjval]
      field_simp

end Landau.Sharp.Trace29
end
