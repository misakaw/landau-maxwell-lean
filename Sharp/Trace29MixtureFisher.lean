module
public import Sharp.Trace29Schur
public import Sharp.Trace29Remainder

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators MatrixOrder

theorem rotatedDiag_smul {d : ℕ} (O : Mat d) (a : Fin d → ℝ) (c : ℝ) :
    rotatedDiag O (fun b => c * a b) = c • rotatedDiag O a := by
  unfold rotatedDiag
  have hdiag : Matrix.diagonal (fun b => c * a b) = c • Matrix.diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [hdiag]
  simp

theorem rotatedPerturbation_eq_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (l : ι → ℝ) (a : Fin d → ℝ) :
    rotatedPerturbation O l a = ∑ i, l i • rotatedDiag (O i) a := by
  unfold rotatedPerturbation
  apply Finset.sum_congr rfl
  intro i hi
  exact rotatedDiag_smul (O i) a (l i)

/-- Assemble the rotated finite Gaussian mixture estimates. The scalar
coordinate inequalities provide the relative Loewner bound; the trace and
largest-eigenvalue bounds control the inverse remainder. -/
theorem rotated_mixture_fisher_bound {d : ℕ} [NeZero d]
    {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ) (l : ι → ℝ)
    (a : Fin d → ℝ) (Q A : Mat d) (β δ y : ℝ)
    (hd : 2 ≤ d) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hy : 0 ≤ y) (hyβ : y ≤ β)
    (hO : ∀ i, Matrix.transpose (O i) * O i = (1 : Mat d))
    (hl : ∀ i, 0 ≤ l i) (hly : ∑ i, l i ≤ y)
    (ha : ∑ b, a b ^ 2 ≤ δ ^ 2)
    (hQeq : Q = rotatedFamily O v)
    (hAeq : A = ∑ i, l i • rotatedDiag (O i) a)
    (hplus : ∀ i b, 0 ≤ δ * v i b + l i * a b)
    (hminus : ∀ i b, 0 ≤ δ * v i b - l i * a b)
    (hQpos : Q.PosDef) (hupper : Q ≤ β • (1 : Mat d))
    (htrace : Matrix.trace Q = (d : ℝ) * y)
    (hβupper : β ≤ (d : ℝ) * y / ((d : ℝ) - 1)) :
    Matrix.trace (A * Q⁻¹ * A * Q⁻¹) ≤ 3 * δ ^ 2 := by
  have hPert : rotatedPerturbation O l a = ∑ i, l i • rotatedDiag (O i) a := by
    exact rotatedPerturbation_eq_sum O l a
  have horder := rotated_order_bound O v l a δ hplus hminus
  have hplusPSD : (δ • Q + A).PosSemidef := by
    rw [hQeq, hAeq, ← hPert]
    simpa [add_comm] using (Matrix.le_iff.mp horder.1)
  have hminusPSD : (δ • Q - A).PosSemidef := by
    rw [hQeq, hAeq, ← hPert]
    exact Matrix.le_iff.mp horder.2
  have hAQ : A * Q⁻¹ * A ≤ δ ^ 2 • Q :=
    aq_from_two_psd Q A δ hQpos (by
      apply Matrix.isHermitian_iff_isSymm.mpr
      rw [hAeq]
      change Matrix.transpose (∑ i, l i • rotatedDiag (O i) a) = _
      simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, rotatedDiag_symmetric]) hδ
      hplusPSD hminusPSD
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQpos.isUnit
  have hInvQ : Q⁻¹ * Q = (1 : Mat d) := Matrix.nonsing_inv_mul Q hdet
  let R : Mat d := Q⁻¹ - β⁻¹ • (1 : Mat d)
  have hInvLo : β⁻¹ • (1 : Mat d) ≤ Q⁻¹ :=
    inverse_lower_of_upper Q β hQpos hβ hupper
  have hRpsd : R.PosSemidef := by
    simpa [R] using (Matrix.le_iff.mp hInvLo)
  have hInv : Q⁻¹ = β⁻¹ • (1 : Mat d) + R := by
    dsimp [R]
    module
  have hRQ : Matrix.trace (R * Q) ≤ 1 :=
    trace_remainder_budget Q R β y hd hβ rfl hInvQ htrace hβupper
  have hAsym : A.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    rw [hAeq]
    change Matrix.transpose (∑ i, l i • rotatedDiag (O i) a) = _
    simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, rotatedDiag_symmetric]
  have hFrob : Matrix.trace (A * A) ≤ δ ^ 2 * y ^ 2 := by
    rw [hAeq]
    exact rotated_sum_frobenius_bound O l a δ y hl hly hO ha
  exact fisher_covariance_bound_three Q A R β δ y hβ hy hyβ
    hAsym hRpsd hInv hAQ hInvLo hFrob hRQ

end Landau.Sharp.Trace29
end
