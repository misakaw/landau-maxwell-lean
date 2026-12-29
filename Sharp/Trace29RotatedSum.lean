module
public import Sharp.Trace29Orthogonal

@[expose] public section
namespace Landau.Sharp.Trace29

/-- A finite positive mixture of orthogonal conjugates keeps the same
Frobenius budget, up to the total mixture mass. -/
theorem rotated_sum_frobenius_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (l : ι → ℝ) (a : Fin d → ℝ) (δ y : ℝ)
    (hl : ∀ i, 0 ≤ l i) (hly : ∑ i, l i ≤ y)
    (hO : ∀ i, Matrix.transpose (O i) * O i = (1 : Mat d))
    (ha : ∑ b, a b ^ 2 ≤ δ ^ 2) :
    Matrix.trace ((∑ i, l i • rotatedDiag (O i) a) *
      (∑ i, l i • rotatedDiag (O i) a)) ≤ δ ^ 2 * y ^ 2 := by
  apply weighted_frobenius_bound l (fun i => rotatedDiag (O i) a) δ y hl hly
  · intro i
    exact rotatedDiag_symmetric (O i) a
  · intro i
    rw [rotatedDiag_frobeniusSq (O i) a (hO i)]
    exact ha

end Landau.Sharp.Trace29
end
