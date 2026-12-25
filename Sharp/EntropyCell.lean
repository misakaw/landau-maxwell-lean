module
public import Sharp.LineMoment
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section

def etaCell (r : ℝ) : ℝ := r * Real.log r

theorem cell_bound (L : ℝ) : ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ≤ L → ‖etaCell x‖ ≤ C := by
  refine ⟨L^2 + 1, ?_⟩
  intro x hx0 hxL
  have h := log_moment_bound (z := 0) hx0 hxL
  norm_num at h
  rw [abs_of_pos hx0] at h
  rw [etaCell, Real.norm_eq_abs, abs_mul, abs_of_pos hx0]
  calc
    x * |Real.log x| ≤ L*x + 1 := h
    _ ≤ L^2 + 1 := by nlinarith [mul_le_mul_of_nonneg_left hxL (hx0.le.trans hxL)]

end
end Landau.Sharp
