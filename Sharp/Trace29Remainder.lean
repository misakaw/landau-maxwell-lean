module
public import Sharp.Trace29GaussianBridge

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix

theorem trace_remainder_budget {d : ℕ} [NeZero d] (Q R : Mat d)
    (β y : ℝ) (hd : 2 ≤ d) (hβ : 0 < β)
    (hR : R = Q⁻¹ - β⁻¹ • (1 : Mat d))
    (hInvQ : Q⁻¹ * Q = (1 : Mat d))
    (htraceQ : Matrix.trace Q = (d : ℝ) * y)
    (hβupper : β ≤ (d : ℝ) * y / ((d : ℝ) - 1)) :
    Matrix.trace (R * Q) ≤ 1 := by
  have htrace : Matrix.trace (R*Q) = (d : ℝ) - (d : ℝ) * y / β := by
    rw [hR, Matrix.sub_mul, Matrix.trace_sub]
    simp only [hInvQ, Matrix.trace_one, Fintype.card_fin]
    rw [show Matrix.trace ((β⁻¹ • (1 : Mat d)) * Q) = β⁻¹ * Matrix.trace Q by simp]
    rw [htraceQ]
    field_simp
  rw [htrace]
  have hdR : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 := by linarith
  have hratio : (d : ℝ) - 1 ≤ (d : ℝ) * y / β := by
    apply (le_div_iff₀ hβ).2
    have hup := (le_div_iff₀ hden).1 hβupper
    nlinarith [hup]
  linarith

end Landau.Sharp.Trace29
end
