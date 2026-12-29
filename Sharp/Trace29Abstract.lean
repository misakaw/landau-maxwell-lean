module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
@[expose] public section
namespace Landau.Sharp
open scoped Matrix MatrixOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Trace29

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem trace_mul_psd_nonneg {d : ℕ} (A B : Mat d)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  let S : Mat d := CFC.sqrt B
  have hS : Sᵀ = S := by
    dsimp [S]
    calc
      (CFC.sqrt B)ᵀ = (CFC.sqrt B)ᴴ := by simp
      _ = star (CFC.sqrt B) := (Matrix.star_eq_conjTranspose _).symm
      _ = CFC.sqrt B := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hSsq : S * S = B := by
    dsimp [S]
    simpa [pow_two] using CFC.sq_sqrt B hB.nonneg
  have hconj : (S * A * S).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same S
    simpa [hS] using h
  have htrace : Matrix.trace (A * B) = Matrix.trace (S * A * S) := by
    calc
      Matrix.trace (A * B) = Matrix.trace (A * (S * S)) := by rw [← hSsq]
      _ = Matrix.trace (S * (A * S)) := Matrix.trace_mul_cycle' A S S
      _ = Matrix.trace (S * A * S) := by rw [← Matrix.mul_assoc]
  rw [htrace]
  exact hconj.trace_nonneg

theorem trace_mul_psd_mono {d : ℕ} (C P Q : Mat d)
    (hC : C.PosSemidef) (hPQ : P ≤ Q) :
    Matrix.trace (C * P) ≤ Matrix.trace (C * Q) := by
  have hdiff : (Q-P).PosSemidef := Matrix.le_iff.mp hPQ
  have hnonneg := trace_mul_psd_nonneg C (Q-P) hC hdiff
  rw [Matrix.mul_sub, Matrix.trace_sub] at hnonneg
  linarith

/-- Dimension-free Fisher covariance comparison. `hAQ` is the Schur
complement consequence of `-δ Q ≤ A ≤ δ Q`. The decomposition of `Q⁻¹`
isolates the one bad direction in the positive remainder `R`. -/
theorem fisher_covariance_bound {d : ℕ} (Q A R : Mat d) (β δ y : ℝ)
    (hβ : 0 < β) (hA : A.IsHermitian) (hR : R.PosSemidef)
    (hInv : Q⁻¹ = β⁻¹ • (1 : Mat d) + R)
    (hAQ : A * Q⁻¹ * A ≤ δ^2 • Q)
    (hInvLo : β⁻¹ • (1 : Mat d) ≤ Q⁻¹)
    (hFrob : Matrix.trace (A*A) ≤ δ^2*y^2)
    (hRQ : Matrix.trace (R*Q) ≤ 1) :
    Matrix.trace (A * Q⁻¹ * A * Q⁻¹) ≤
      δ^2 * ((y/β)^2 + 2) := by
  have hA2 : A*A ≤ (β*δ^2) • Q := by
    have hAi : Aᵀ = A := by
      calc
        Aᵀ = Aᴴ := by simp
        _ = star A := (Matrix.star_eq_conjTranspose A).symm
        _ = A := hA.star_eq
    have hdiff : (Q⁻¹ - β⁻¹ • (1 : Mat d)).PosSemidef :=
      Matrix.le_iff.mp hInvLo
    have hconj := hdiff.conjTranspose_mul_mul_same A
    have hconj' : (A * (Q⁻¹ - β⁻¹ • (1 : Mat d)) * A).PosSemidef := by
      simpa [hAi] using hconj
    have hmat : A*Q⁻¹*A - A*(β⁻¹ • (1 : Mat d))*A =
        A*(Q⁻¹-β⁻¹ • (1 : Mat d))*A := by noncomm_ring
    have horder : A * (β⁻¹ • (1 : Mat d)) * A ≤ A * Q⁻¹ * A := by
      apply Matrix.le_iff.mpr
      rw [hmat]
      exact hconj'
    have horder' : A * (β⁻¹ • (1 : Mat d)) * A ≤ δ^2 • Q := horder.trans hAQ
    have hscale : A * (β⁻¹ • (1 : Mat d)) * A = β⁻¹ • (A*A) := by
      simp
    have hsmall : β⁻¹ • (A*A) ≤ δ^2 • Q := by simpa [hscale] using horder'
    have hβ0 : 0 ≤ β := hβ.le
    have hmul := smul_le_smul_of_nonneg_left hsmall hβ0
    have hcancel : β • (β⁻¹ • (A*A)) = A*A := by
      rw [smul_smul]
      have hb : β * β⁻¹ = 1 := by field_simp
      rw [hb, one_smul]
    simpa [hcancel, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hTerm2 : Matrix.trace (R * (A*A)) / β ≤ δ^2 := by
    have h := trace_mul_psd_mono R (A*A) ((β*δ^2) • Q) hR hA2
    have hscaled : Matrix.trace (R * ((β*δ^2) • Q)) =
        (β*δ^2) * Matrix.trace (R*Q) := by
      simp
    rw [hscaled] at h
    have hβpos : 0 < β := hβ
    have hcoef : 0 ≤ β*δ^2 := mul_nonneg hβ.le (sq_nonneg δ)
    have hbound : β*δ^2*Matrix.trace (R*Q) ≤ β*δ^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hRQ hcoef]
    rw [div_le_iff₀ hβpos]
    nlinarith [h, hbound]
  have hTerm3 : Matrix.trace (R * (A*Q⁻¹*A)) ≤ δ^2 := by
    have h := trace_mul_psd_mono R (A*Q⁻¹*A) (δ^2 • Q) hR hAQ
    have hcoef : 0 ≤ δ^2 := sq_nonneg δ
    have hbound : δ^2*Matrix.trace (R*Q) ≤ δ^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hRQ hcoef]
    rw [show Matrix.trace (R * (δ^2 • Q)) = δ^2*Matrix.trace (R*Q) by
      simp] at h
    exact h.trans hbound
  have hexpand : Matrix.trace (A*Q⁻¹*A*Q⁻¹) =
      Matrix.trace (A*A)/β^2 + Matrix.trace (R*(A*A))/β +
        Matrix.trace (R*(A*Q⁻¹*A)) := by
    let c : ℝ := β⁻¹
    have hprod : A*(c • (1:Mat d)+R)*A*(c • (1:Mat d)+R) =
        c^2 • (A*A) + c • (A*R*A) + c • (A*A*R) + A*R*A*R := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one]
      module
    have h1 : Matrix.trace (A*R*A) = Matrix.trace (R*(A*A)) := by
      calc
        Matrix.trace (A*R*A) = Matrix.trace (A*(R*A)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((R*A)*A) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (R*(A*A)) := by simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (A*A*R) = Matrix.trace (R*(A*A)) :=
      Matrix.trace_mul_comm _ _
    have h4 : Matrix.trace (A*R*A*R) = Matrix.trace (R*(A*R*A)) := by
      exact Matrix.trace_mul_comm (A*R*A) R
    have hmid : Matrix.trace (A*(c • (1:Mat d)+R)*A*(c • (1:Mat d)+R)) =
        c^2*Matrix.trace (A*A) + 2*c*Matrix.trace (R*(A*A)) +
          Matrix.trace (R*(A*R*A)) := by
      calc
        _ = Matrix.trace (c^2 • (A*A) + c • (A*R*A) +
              c • (A*A*R) + A*R*A*R) := congrArg Matrix.trace hprod
        _ = _ := by
          simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
          rw [h1, h2, h4]
          nlinarith
    have hprod2 : A*Q⁻¹*A = c • (A*A) + A*R*A := by
      rw [hInv]
      dsimp [c]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      simp [Matrix.add_mul, Matrix.mul_assoc]
    have h3 : Matrix.trace (R*(A*Q⁻¹*A)) =
        c*Matrix.trace (R*(A*A)) + Matrix.trace (R*(A*R*A)) := by
      rw [hprod2]
      simp only [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.mul_smul, smul_eq_mul]
    calc
      Matrix.trace (A*Q⁻¹*A*Q⁻¹) =
          Matrix.trace (A*(c • (1:Mat d)+R)*A*(c • (1:Mat d)+R)) := by
            rw [hInv]
      _ = c^2*Matrix.trace (A*A) + 2*c*Matrix.trace (R*(A*A)) +
            Matrix.trace (R*(A*R*A)) := hmid
      _ = Matrix.trace (A*A)/β^2 + Matrix.trace (R*(A*A))/β +
            Matrix.trace (R*(A*Q⁻¹*A)) := by
            rw [h3]
            dsimp [c]
            field_simp
            ring
  rw [hexpand]
  have hmain : Matrix.trace (A*A)/β^2 ≤ δ^2*(y/β)^2 := by
    have h := div_le_div_of_nonneg_right hFrob (sq_nonneg β)
    have hEq : δ^2*y^2/β^2 = δ^2*(y/β)^2 := by field_simp
    rw [hEq] at h
    exact h
  have hterm2' : Matrix.trace (R*(A*A))/β ≤ δ^2 := by
    exact hTerm2
  nlinarith [hmain, hterm2', hTerm3]

end Trace29
end
end Landau.Sharp
