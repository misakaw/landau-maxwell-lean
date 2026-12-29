module
public import Sharp.Trace29Abstract

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix MatrixOrder

/-- When the covariance scale dominates the exceptional direction, the Fisher
quadratic perturbation is bounded by three times the squared relative error. -/
theorem fisher_covariance_bound_three {d : ℕ} (Q A R : Mat d) (β δ y : ℝ)
    (hβ : 0 < β) (hy : 0 ≤ y) (hyβ : y ≤ β)
    (hA : A.IsHermitian) (hR : R.PosSemidef)
    (hInv : Q⁻¹ = β⁻¹ • (1 : Mat d) + R)
    (hAQ : A * Q⁻¹ * A ≤ δ^2 • Q)
    (hInvLo : β⁻¹ • (1 : Mat d) ≤ Q⁻¹)
    (hFrob : Matrix.trace (A*A) ≤ δ^2*y^2)
    (hRQ : Matrix.trace (R*Q) ≤ 1) :
    Matrix.trace (A*Q⁻¹*A*Q⁻¹) ≤ 3*δ^2 := by
  have hbase := fisher_covariance_bound Q A R β δ y hβ hA hR
    hInv hAQ hInvLo hFrob hRQ
  have hratio : 0 ≤ y / β ∧ y / β ≤ 1 := by
    constructor
    · exact div_nonneg hy hβ.le
    · exact (div_le_one hβ).2 hyβ
  have hsq : (y/β)^2 ≤ 1 := by nlinarith [sq_nonneg (y/β)]
  nlinarith [hbase, sq_nonneg δ]

end Landau.Sharp.Trace29
end
