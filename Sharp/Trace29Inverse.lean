module
public import Sharp.Trace29Upper

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped MatrixOrder
set_option maxHeartbeats 1800000

theorem inverse_lower_of_upper {d : ℕ} [DecidableEq (Fin d)]
    (Q : Mat d) (β : ℝ) (hQ : Q.PosDef) (hβ : 0 < β)
    (hupper : Q ≤ β • (1 : Mat d)) :
    β⁻¹ • (1 : Mat d) ≤ Q⁻¹ := by
  let b : ℝ := β⁻¹
  let R : Mat d := Q⁻¹ - b • (1 : Mat d)
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQinvQ : Q⁻¹ * Q = (1 : Mat d) := Matrix.nonsing_inv_mul Q hdet
  have hQQinv : Q * Q⁻¹ = (1 : Mat d) := Matrix.mul_nonsing_inv Q hdet
  have hQinvHerm : (Q⁻¹).IsHermitian := hQ.inv.isHermitian
  have hBherm : (b • (1 : Mat d)).IsHermitian := by simp
  have hRherm : R.IsHermitian := by
    dsimp [R]
    exact hQinvHerm.sub hBherm
  have hRT : Matrix.transpose R = R := by
    calc
      Matrix.transpose R = Matrix.conjTranspose R := by simp
      _ = star R := (Matrix.star_eq_conjTranspose R).symm
      _ = R := hRherm.star_eq
  have hb : b ^ 2 * β = b := by
    dsimp [b]
    field_simp
  have hBQ : (b • (1 : Mat d)) * Q = b • Q := by simp
  have hQB : Q * (b • (1 : Mat d)) = b • Q := by simp
  have hBB : (b • Q) * (b • (1 : Mat d)) = b ^ 2 • Q := by
    rw [Matrix.smul_mul, hQB, smul_smul, pow_two]
  have hRQR : R * Q * R =
      Q⁻¹ - b • (1 : Mat d) - b • (1 : Mat d) + b ^ 2 • Q := by
    dsimp [R]
    calc
      (Q⁻¹ - b • (1 : Mat d)) * Q * (Q⁻¹ - b • (1 : Mat d)) =
          (Q⁻¹ * Q - (b • (1 : Mat d)) * Q) * (Q⁻¹ - b • (1 : Mat d)) := by
            rw [Matrix.sub_mul]
      _ = ((1 : Mat d) - b • Q) * (Q⁻¹ - b • (1 : Mat d)) := by rw [hQinvQ, hBQ]
      _ = (1 : Mat d) * Q⁻¹ - (1 : Mat d) * (b • (1 : Mat d)) -
          (b • Q) * Q⁻¹ + (b • Q) * (b • (1 : Mat d)) := by
            noncomm_ring
            simp only [smul_add, smul_smul]
            module
      _ = Q⁻¹ - b • (1 : Mat d) - b • (1 : Mat d) + b ^ 2 • Q := by
            rw [one_mul, show (1 : Mat d) * (b • (1 : Mat d)) = b • (1 : Mat d) by simp,
              show (b • Q) * Q⁻¹ = b • (Q * Q⁻¹) by rw [Matrix.smul_mul], hBB, hQQinv]
  have hident : R = Matrix.transpose R * Q * R + b ^ 2 • (β • (1 : Mat d) - Q) := by
    calc
      R = R * Q * R + b ^ 2 • (β • (1 : Mat d) - Q) := by
        rw [hRQR]
        simp only [smul_sub, smul_smul]
        rw [show b ^ 2 * β = b by exact hb]
        module
      _ = Matrix.transpose R * Q * R + b ^ 2 • (β • (1 : Mat d) - Q) := by rw [hRT]
  have hfirst : (Matrix.transpose R * Q * R).PosSemidef := by
    exact hQ.posSemidef.conjTranspose_mul_mul_same R
  have hsecond : (b ^ 2 • (β • (1 : Mat d) - Q)).PosSemidef := by
    exact (Matrix.le_iff.mp hupper).smul (sq_nonneg b)
  have hRpsd : R.PosSemidef := by
    rw [hident]
    exact hfirst.add hsecond
  apply Matrix.le_iff.mpr
  dsimp [R, b] at hRpsd ⊢
  exact hRpsd

end Landau.Sharp.Trace29
end
