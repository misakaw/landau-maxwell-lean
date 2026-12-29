module
public import Sharp.Trace29Orthogonal

@[expose] public section
namespace Landau.Sharp.Trace29

/-- A diagonal matrix with nonnegative entries stays positive semidefinite
under orthogonal conjugation and finite summation. -/
theorem rotatedDiag_posSemidef {d : ℕ} (O : Mat d) (v : Fin d → ℝ)
    (hv : ∀ i, 0 ≤ v i) : (rotatedDiag O v).PosSemidef := by
  have hD : (Matrix.diagonal v).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun i => hv i
  have h := hD.conjTranspose_mul_mul_same (Matrix.transpose O)
  simpa [rotatedDiag, Matrix.transpose_transpose, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc] using h

theorem rotatedFamily_posSemidef {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ)
    (hv : ∀ i b, 0 ≤ v i b) :
    (∑ i, rotatedDiag (O i) (v i)).PosSemidef := by
  apply Matrix.posSemidef_sum Finset.univ
  intro i hi
  exact rotatedDiag_posSemidef (O i) (v i) (hv i)

end Landau.Sharp.Trace29
end
