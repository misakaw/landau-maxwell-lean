module
public import Sharp.Trace29PhysicalMixture

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators MatrixOrder

theorem rotatedDiag_le_const {d : ℕ} (O : Mat d) (v : Fin d → ℝ) (c : ℝ)
    (hO : O * Matrix.transpose O = (1 : Mat d))
    (hv : ∀ b, v b ≤ c) : rotatedDiag O v ≤ c • (1 : Mat d) := by
  have hconst : rotatedDiag O (fun _ => c) = c • (1 : Mat d) := by
    unfold rotatedDiag
    have hd : Matrix.diagonal (fun _ : Fin d => c) = c • (1 : Mat d) := by
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply]
    rw [hd]
    simp [hO]
  have hdiff : c • (1 : Mat d) - rotatedDiag O v =
      rotatedDiag O (fun b => c - v b) := by
    rw [← hconst]
    have hlin := rotatedDiag_linear O (fun _ => c) (fun b => -v b) 1
    simpa [rotatedDiag_neg, sub_eq_add_neg] using hlin
  apply Matrix.le_iff.mpr
  rw [hdiff]
  exact rotatedDiag_posSemidef O (fun b => c - v b) (fun b => sub_nonneg.mpr (hv b))

theorem rotatedFamily_le_const {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ) (c : ι → ℝ)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hv : ∀ i b, v i b ≤ c i) :
    rotatedFamily O v ≤ (∑ i, c i) • (1 : Mat d) := by
  apply Matrix.le_iff.mpr
  rw [show (∑ i, c i) • (1 : Mat d) - rotatedFamily O v =
      ∑ i, (c i • (1 : Mat d) - rotatedDiag (O i) (v i)) by
        rw [Finset.sum_smul, Finset.sum_sub_distrib]
        rfl]
  apply Matrix.posSemidef_sum Finset.univ
  intro i hi
  exact Matrix.le_iff.mp (rotatedDiag_le_const (O i) (v i) (c i) (hO i) (hv i))

end Landau.Sharp.Trace29
end
