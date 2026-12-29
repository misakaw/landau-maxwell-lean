module
public import Sharp.Trace29PhysicalFisher

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators MatrixOrder

theorem rotatedDiag_ge_const {d : ℕ} (O : Mat d) (v : Fin d → ℝ) (c : ℝ)
    (hO : O * Matrix.transpose O = (1 : Mat d))
    (hv : ∀ b, c ≤ v b) : c • (1 : Mat d) ≤ rotatedDiag O v := by
  have hconst : rotatedDiag O (fun _ => c) = c • (1 : Mat d) := by
    unfold rotatedDiag
    have hd : Matrix.diagonal (fun _ : Fin d => c) = c • (1 : Mat d) := by
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply]
    rw [hd]
    simp [hO]
  have hdiff : rotatedDiag O v - c • (1 : Mat d) =
      rotatedDiag O (fun b => v b - c) := by
    rw [← hconst]
    have hlin := rotatedDiag_linear O v (fun _ => -c) 1
    simpa [rotatedDiag_neg, sub_eq_add_neg] using hlin
  apply Matrix.le_iff.mpr
  rw [hdiff]
  exact rotatedDiag_posSemidef O (fun b => v b - c)
    (fun b => sub_nonneg.mpr (hv b))

theorem rotatedFamily_ge_component_floor {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (v : ι → Fin d → ℝ) (c : ι → ℝ)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hv : ∀ i b, c i ≤ v i b) :
    (∑ i, c i) • (1 : Mat d) ≤ rotatedFamily O v := by
  apply Matrix.le_iff.mpr
  rw [show rotatedFamily O v - (∑ i, c i) • (1 : Mat d) =
      ∑ i, (rotatedDiag (O i) (v i) - c i • (1 : Mat d)) by
        rw [rotatedFamily]
        calc
          (∑ i, rotatedDiag (O i) (v i)) - (∑ i, c i) • (1 : Mat d) =
              (∑ i, rotatedDiag (O i) (v i)) - ∑ i, c i • (1 : Mat d) := by
                rw [← Finset.sum_smul]
          _ = ∑ i, (rotatedDiag (O i) (v i) - c i • (1 : Mat d)) := by
                rw [Finset.sum_sub_distrib]]
  apply Matrix.posSemidef_sum Finset.univ
  intro i hi
  exact Matrix.le_iff.mp (rotatedDiag_ge_const (O i) (v i) (c i) (hO i) (hv i))

/-- The reciprocal cap used after the near-line recovery comparison. -/
theorem precision_ratio_39_40 {n y Vmin : ℝ}
    (hn : 0 < n) (hy : 0 < y)
    (hmin : (39 / 40 : ℝ) * n * y ^ 2 ≤ Vmin) :
    y ^ 2 / Vmin ≤ 40 / (39 * n) := by
  have hV : 0 < Vmin := by
    have hbase : 0 < (39 / 40 : ℝ) * n * y ^ 2 := by positivity
    linarith
  calc
    y ^ 2 / Vmin ≤ y ^ 2 / ((39 / 40 : ℝ) * n * y ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hmin
    _ = 40 / (39 * n) := by field_simp

/-- Componentwise lower variances imply a scalar covariance floor, and the
`39/40` floor gives the requested normalized precision cap. -/
theorem physical_path_precision_cap {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (δ₀ j θ : ℝ) (a : Fin d → ℝ) (n y : ℝ)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hfloor : ∀ i b,
      (39 / 40 : ℝ) * n * y ^ 2 * (l i / (∑ q, l q)) ≤
        physicalStepVariance k (w i) (l i) δ₀ j θ a b)
    (hL : 0 < ∑ i, l i) (hn : 0 < n) (hy : 0 < y) :
    (∑ i, (39 / 40 : ℝ) * n * y ^ 2 * (l i / (∑ q, l q))) •
        (1 : Mat d) ≤
      rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b) ∧
      y ^ 2 / (∑ i, (39 / 40 : ℝ) * n * y ^ 2 * (l i / (∑ q, l q))) ≤
        40 / (39 * n) := by
  have hmat := rotatedFamily_ge_component_floor O
    (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b)
    (fun i => (39 / 40 : ℝ) * n * y ^ 2 * (l i / (∑ q, l q))) hO hfloor
  have hsum :
      (∑ i, (39 / 40 : ℝ) * n * y ^ 2 * (l i / (∑ q, l q))) =
        (39 / 40 : ℝ) * n * y ^ 2 := by
    calc
      (∑ i, (39 / 40 : ℝ) * n * y ^ 2 * (l i / (∑ q, l q))) =
          (39 / 40 : ℝ) * n * y ^ 2 * ∑ i, (l i / (∑ q, l q)) := by
            rw [Finset.mul_sum]
      _ = (39 / 40 : ℝ) * n * y ^ 2 := by
            rw [← Finset.sum_div, div_self hL.ne']
            ring
  constructor
  · exact hmat
  · rw [hsum]
    exact precision_ratio_39_40 hn hy le_rfl

end Landau.Sharp.Trace29
end
