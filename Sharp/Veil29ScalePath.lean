module
public import Sharp.Veil29ScaleDerivative
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Filter
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Linear interpolation of coupled standard deviations. -/
def scalePath {n : ℕ} (σ τ : Fin n → ℝ) (q : ℝ) (i : Fin n) : ℝ :=
  σ i + q * (τ i - σ i)

theorem scalePath_hasDerivAt {n : ℕ} (σ τ : Fin n → ℝ)
    (q : ℝ) (i : Fin n) :
    HasDerivAt (fun u => scalePath σ τ u i) (τ i - σ i) q := by
  have h : HasDerivAt (fun u => u * (τ i - σ i)) (τ i - σ i) q := by
    have hid := (hasDerivAt_id q).const_mul (τ i - σ i)
    convert hid using 1
    · funext u
      simp only [id_eq]
      ring
    · ring
  have hsum := (hasDerivAt_const q (σ i)).add h
  convert hsum using 1
  · funext u
    simp [scalePath]
  · ring

theorem scalePath_pos {n : ℕ} (σ τ : Fin n → ℝ) (q : ℝ) (i : Fin n)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 < σ i) (hτ : 0 < τ i) :
    0 < scalePath σ τ q i := by
  rw [scalePath, show σ i + q * (τ i - σ i) = (1-q)*σ i+q*τ i by ring]
  by_cases hq : q = 1
  · subst q
    simp only [sub_self, zero_mul, zero_add, one_mul]
    exact hτ
  · have hqlt : q < 1 := lt_of_le_of_ne hq1 hq
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by linarith) hσ) (mul_nonneg hq0 hτ.le)

theorem scalePath_gauss_hasDerivAt {n : ℕ} (σ τ : Fin n → ℝ)
    (q : ℝ) (i : Fin n) (x : Space 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : 0 < σ i) (hτ : 0 < τ i) :
    HasDerivAt (fun u => gauss (d := 1) (scalePath σ τ u i ^ 2) x)
      (gauss (d := 1) (scalePath σ τ q i ^ 2) x *
        ((τ i-σ i) / scalePath σ τ q i) *
          ((x 0 / scalePath σ τ q i)^2 - 1)) q := by
  exact scale_gauss_hasDerivAt (fun u => scalePath σ τ u i) (τ i-σ i) q x
    (scalePath_hasDerivAt σ τ q i)
    (scalePath_pos σ τ q i hq0 hq1 hσ hτ)

theorem scalePath_score_hasDerivAt {n : ℕ} (σ τ : Fin n → ℝ)
    (q : ℝ) (i : Fin n) (x : Space 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : 0 < σ i) (hτ : 0 < τ i) :
    HasDerivAt (fun u => -(x 0) / scalePath σ τ u i ^ 2)
      (2 * (x 0) * (τ i-σ i) / (scalePath σ τ q i)^3) q := by
  exact scale_score_hasDerivAt (fun u => scalePath σ τ u i) (τ i-σ i) q x
    (scalePath_hasDerivAt σ τ q i)
    (scalePath_pos σ τ q i hq0 hq1 hσ hτ)

end Veil29
end
end Landau.Sharp
