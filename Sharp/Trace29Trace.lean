module
public import Sharp.Trace29Order

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators

theorem trace_rotatedDiag {d : ℕ} (O : Mat d) (v : Fin d → ℝ)
    (hO : Matrix.transpose O * O = (1 : Mat d)) :
    Matrix.trace (rotatedDiag O v) = ∑ b, v b := by
  calc
    Matrix.trace (rotatedDiag O v) =
        Matrix.trace (Matrix.transpose O * (O * Matrix.diagonal v)) := by
      unfold rotatedDiag
      exact Matrix.trace_mul_comm (O * Matrix.diagonal v) (Matrix.transpose O)
    _ = Matrix.trace (Matrix.diagonal v) := by
      calc
        _ = Matrix.trace ((Matrix.transpose O * O) * Matrix.diagonal v) := by
          simp [Matrix.mul_assoc]
        _ = _ := by rw [hO]; simp
    _ = ∑ b, v b := by simp [Matrix.trace]

theorem trace_rotatedFamily {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ)
    (hO : ∀ i, Matrix.transpose (O i) * O i = (1 : Mat d)) :
    Matrix.trace (rotatedFamily O v) = ∑ i, ∑ b, v i b := by
  simp [rotatedFamily, trace_rotatedDiag, hO]

end Landau.Sharp.Trace29
end
