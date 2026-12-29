module
public import Sharp.Trace29PSD

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators
open scoped MatrixOrder

def rotatedFamily {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ) : Mat d :=
  ∑ i, rotatedDiag (O i) (v i)

def rotatedPerturbation {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (l : ι → ℝ) (a : Fin d → ℝ) : Mat d :=
  ∑ i, rotatedDiag (O i) (fun b => l i * a b)

theorem rotatedDiag_linear {d : ℕ} (O : Mat d) (u v : Fin d → ℝ) (c : ℝ) :
    c • rotatedDiag O u + rotatedDiag O v =
      rotatedDiag O (fun b => c * u b + v b) := by
  have hdiag : c • Matrix.diagonal u + Matrix.diagonal v =
      Matrix.diagonal (fun b => c * u b + v b) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  calc
    c • rotatedDiag O u + rotatedDiag O v =
        O * (c • Matrix.diagonal u + Matrix.diagonal v) * Matrix.transpose O := by
      simp [rotatedDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = rotatedDiag O (fun b => c * u b + v b) := by rw [hdiag]; rfl

theorem rotatedDiag_neg {d : ℕ} (O : Mat d) (v : Fin d → ℝ) :
    rotatedDiag O (fun b => -v b) = -rotatedDiag O v := by
  ext i j
  simp [rotatedDiag, Matrix.mul_apply, Matrix.diagonal]

theorem rotated_order_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ) (l : ι → ℝ)
    (a : Fin d → ℝ) (δ : ℝ)
    (hp : ∀ i b, 0 ≤ δ * v i b + l i * a b)
    (hm : ∀ i b, 0 ≤ δ * v i b - l i * a b) :
    -δ • rotatedFamily O v ≤ rotatedPerturbation O l a ∧
      rotatedPerturbation O l a ≤ δ • rotatedFamily O v := by
  have hplus : δ • rotatedFamily O v + rotatedPerturbation O l a =
      rotatedFamily O (fun i b => δ * v i b + l i * a b) := by
    unfold rotatedFamily rotatedPerturbation
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact rotatedDiag_linear (O i) (v i) (fun b => l i * a b) δ
  have hminus : δ • rotatedFamily O v - rotatedPerturbation O l a =
      rotatedFamily O (fun i b => δ * v i b - l i * a b) := by
    unfold rotatedFamily rotatedPerturbation
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlin := rotatedDiag_linear (O i) (v i) (fun b => -(l i * a b)) δ
    simpa [sub_eq_add_neg, rotatedDiag_neg] using hlin
  constructor
  · apply Matrix.le_iff.mpr
    rw [show -δ • rotatedFamily O v = -(δ • rotatedFamily O v) by simp,
      sub_neg_eq_add, add_comm, hplus]
    exact rotatedFamily_posSemidef O (fun i b => δ * v i b + l i * a b) hp
  · apply Matrix.le_iff.mpr
    rw [hminus]
    exact rotatedFamily_posSemidef O (fun i b => δ * v i b - l i * a b) hm

end Landau.Sharp.Trace29
end
