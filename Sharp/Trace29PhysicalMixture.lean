module
public import Sharp.Trace29PhysicalTrace

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators

theorem physical_mixture_trace {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ) (w : ι → ℝ) (y : ℝ)
    (hO : ∀ i, Matrix.transpose (O i) * O i = (1 : Mat d))
    (hstep : ∀ i, ∑ b, v i b = (d : ℝ) * w i)
    (hw : ∑ i, w i = y) :
    Matrix.trace (rotatedFamily O v) = (d : ℝ) * y := by
  rw [trace_rotatedFamily O v hO]
  calc
    (∑ i, ∑ b, v i b) = ∑ i, (d : ℝ) * w i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hstep i
    _ = (d : ℝ) * y := by rw [← Finset.mul_sum, hw]

end Landau.Sharp.Trace29
end
