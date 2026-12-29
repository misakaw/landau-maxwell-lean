module
public import Sharp.Trace29RotatedSum
public import Sharp.Trace29Consequence

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix MatrixOrder

/-- The finite orthogonal-mixture estimate feeds directly into the Gaussian
Fisher covariance perturbation bound. -/
theorem rotated_gaussian_fisher_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (l : ι → ℝ) (a : Fin d → ℝ)
    (Q A R : Mat d) (β δ y : ℝ)
    (hl : ∀ i, 0 ≤ l i) (hly : ∑ i, l i ≤ y)
    (hO : ∀ i, Matrix.transpose (O i) * O i = (1 : Mat d))
    (ha : ∑ b, a b ^ 2 ≤ δ ^ 2)
    (hA : A = ∑ i, l i • rotatedDiag (O i) a)
    (hβ : 0 < β) (hy : 0 ≤ y) (hyβ : y ≤ β)
    (hAsym : A.IsHermitian) (hR : R.PosSemidef)
    (hInv : Q⁻¹ = β⁻¹ • (1 : Mat d) + R)
    (hAQ : A * Q⁻¹ * A ≤ δ^2 • Q)
    (hInvLo : β⁻¹ • (1 : Mat d) ≤ Q⁻¹)
    (hRQ : Matrix.trace (R*Q) ≤ 1) :
    Matrix.trace (A*Q⁻¹*A*Q⁻¹) ≤ 3*δ^2 := by
  have hFrob : Matrix.trace (A*A) ≤ δ^2*y^2 := by
    rw [hA]
    exact rotated_sum_frobenius_bound O l a δ y hl hly hO ha
  exact fisher_covariance_bound_three Q A R β δ y hβ hy hyβ hAsym hR
    hInv hAQ hInvLo hFrob hRQ

end Landau.Sharp.Trace29
end
