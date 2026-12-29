module
public import Sharp.Trace29Rotated

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators

/-- Orthogonal conjugation preserves symmetry and Frobenius mass. -/
def rotatedDiag {d : ℕ} (O : Mat d) (a : Fin d → ℝ) : Mat d :=
  O * Matrix.diagonal a * Matrix.transpose O

theorem rotatedDiag_symmetric {d : ℕ} (O : Mat d) (a : Fin d → ℝ) :
    Matrix.transpose (rotatedDiag O a) = rotatedDiag O a := by
  have hD : Matrix.transpose (Matrix.diagonal a) = Matrix.diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [Matrix.diagonal, hij, hji]
  simp [rotatedDiag, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, hD]

theorem trace_eq_frobeniusSq {d : ℕ} (A : Mat d)
    (hA : Matrix.transpose A = A) :
    Matrix.trace (A*A) = frobeniusSq A := by
  have hsym (r s : Fin d) : A s r = A r s := by
    have he := congrArg (fun M : Mat d => M r s) hA
    simpa [Matrix.transpose_apply] using he
  simp [frobeniusSq, Matrix.trace, Matrix.mul_apply, hsym, pow_two]

theorem rotatedDiag_frobeniusSq {d : ℕ} (O : Mat d) (a : Fin d → ℝ)
    (hO : Matrix.transpose O * O = (1 : Mat d)) :
    frobeniusSq (rotatedDiag O a) = ∑ i, a i ^ 2 := by
  let D : Mat d := Matrix.diagonal a
  have hDsq : D * D = Matrix.diagonal (fun i => a i ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.mul_apply, Matrix.diagonal, pow_two]
    · simp [D, Matrix.mul_apply, Matrix.diagonal, hij]
  rw [← trace_eq_frobeniusSq (rotatedDiag O a) (rotatedDiag_symmetric O a)]
  calc
    Matrix.trace (rotatedDiag O a * rotatedDiag O a) =
        Matrix.trace (O * Matrix.diagonal (fun i => a i ^ 2) * Matrix.transpose O) := by
      change Matrix.trace ((O * D * Matrix.transpose O) *
          (O * D * Matrix.transpose O)) = _
      rw [show (O * D * Matrix.transpose O) *
          (O * D * Matrix.transpose O) = O * D * (Matrix.transpose O * O) * D *
            Matrix.transpose O by simp only [Matrix.mul_assoc]]
      simp [Matrix.mul_assoc, hO, hDsq]
    _ = Matrix.trace (Matrix.diagonal (fun i => a i ^ 2)) := by
      calc
        _ = Matrix.trace (Matrix.transpose O *
              (O * Matrix.diagonal (fun i => a i ^ 2))) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal (fun i => a i ^ 2)) := by
            calc
              _ = Matrix.trace ((Matrix.transpose O * O) *
                    Matrix.diagonal (fun i => a i ^ 2)) := by simp [Matrix.mul_assoc]
              _ = _ := by rw [hO]; simp
    _ = ∑ i, a i ^ 2 := by simp [Matrix.trace]

end Landau.Sharp.Trace29
end
