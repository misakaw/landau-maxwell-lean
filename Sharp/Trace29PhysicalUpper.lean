module
public import Sharp.Trace29Upper
public import Sharp.Trace29PhysicalTrace

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators MatrixOrder

theorem physical_step_component_upper {d : ℕ} (k : Fin d)
    (w l j δ θ : ℝ) (a : Fin d → ℝ) (b : Fin d)
    (hl : 0 ≤ l) (hj : 0 ≤ j)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : a b ≤ j * δ) :
    physicalStepVariance k w l δ j θ a b ≤ w + j * l := by
  by_cases hbk : b = k
  · subst b
    unfold physicalStepVariance
    simp
    have h1 : 0 ≤ (1 - δ) * l := mul_nonneg (sub_nonneg.mpr hδ1) hl
    have h2 : 0 ≤ j * l := mul_nonneg hj hl
    nlinarith
  · have hprod : θ * a b ≤ j * δ := by
      by_cases ha0 : 0 ≤ a b
      · calc
          θ * a b ≤ 1 * a b := mul_le_mul_of_nonneg_right hθ1 ha0
          _ = a b := by ring
          _ ≤ j * δ := ha
      · have hneg : θ * a b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (le_of_not_ge ha0)
        nlinarith [mul_nonneg hj hδ0]
    unfold physicalStepVariance
    simp [hbk]
    have hmul := mul_le_mul_of_nonneg_left hprod hl
    nlinarith [hmul, mul_nonneg hj (sub_nonneg.mpr hδ1), mul_nonneg hl hj]

theorem physical_covariance_upper {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (j δ θ : ℝ) (a : Fin d → ℝ) (β : ℝ)
    (hO : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hl : ∀ i, 0 ≤ l i)
    (hj : 0 ≤ j) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : ∀ b, a b ≤ j * δ)
    (hβ : β = ∑ i, (w i + j * l i)) :
    rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b) ≤
      β • (1 : Mat d) := by
  have hbound := rotatedFamily_le_const O
    (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b)
    (fun i => w i + j * l i) hO
    (fun i b => physical_step_component_upper k (w i) (l i) j δ θ a b
      (hl i) hj hδ0 hδ1 hθ0 hθ1 (ha b))
  rw [← hβ] at hbound
  exact hbound

end Landau.Sharp.Trace29
end
