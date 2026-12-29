module
public import Sharp.Trace29Abstract

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators

/-- The cold-coordinate perturbations have zero mean and dimension-free squared mass. -/
theorem cold_coefficients {q : ℕ} (hq : 0 < q) (j δ : ℝ)
    (hj : j * (q : ℝ) = 1)
    (z : Fin q → ℝ) (hz : ∀ b, 0 ≤ z b)
    (hzsum : ∑ b, z b = (q : ℝ) * δ) :
    (∑ b, j * (δ - z b)) = 0 ∧
      (∑ b, (j * (δ - z b)) ^ 2) ≤ δ ^ 2 := by
  have hcard : (∑ _b : Fin q, (δ : ℝ)) = (q : ℝ) * δ := by simp
  have hsum : (∑ b : Fin q, j * (δ - z b)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcard, hzsum]
    simp
  have hzsq : (∑ b : Fin q, z b ^ 2) ≤ ((q : ℝ) * δ) ^ 2 := by
    simpa [hzsum] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := z) (fun b _ => hz b))
  have hdiff : (∑ b : Fin q, (δ - z b) ^ 2) ≤
      ((q : ℝ) * δ) ^ 2 - (q : ℝ) * δ ^ 2 := by
    have hcross2 : (∑ b : Fin q, 2 * δ * z b) = 2 * δ * (∑ b, z b) := by
      rw [Finset.mul_sum]
    have hident : (∑ b : Fin q, (δ - z b) ^ 2) =
        (q : ℝ) * δ ^ 2 - 2 * δ * (∑ b, z b) + (∑ b, z b ^ 2) := by
      simp_rw [sub_sq]
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_sub_distrib]
      have hcardSq : (∑ _b : Fin q, δ ^ 2) = (q : ℝ) * δ ^ 2 := by simp
      rw [hcardSq, hcross2]
    rw [hident, hzsum]
    nlinarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqmul : j ^ 2 * ((q : ℝ) * δ ^ 2) ≤ δ ^ 2 := by
    have hjsq : j ^ 2 * (q : ℝ) ^ 2 = 1 := by nlinarith [hj]
    have hqone : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hq)
    have hjval : j = 1 / (q : ℝ) := by
      field_simp
      nlinarith [hj]
    have hfac : j ^ 2 * (q : ℝ) ≤ 1 := by
      rw [hjval]
      field_simp
      nlinarith [hqone]
    calc
      j ^ 2 * ((q : ℝ) * δ ^ 2) = (j ^ 2 * (q : ℝ)) * δ ^ 2 := by ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg δ)
      _ = δ ^ 2 := by ring
  have hscaled : (∑ b : Fin q, (j * (δ - z b)) ^ 2) =
      j ^ 2 * (∑ b : Fin q, (δ - z b) ^ 2) := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
  constructor
  · exact hsum
  · rw [hscaled]
    have hfinal : j ^ 2 * (∑ b : Fin q, (δ - z b) ^ 2) ≤
        j ^ 2 * (((q : ℝ) * δ) ^ 2 - (q : ℝ) * δ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hdiff (sq_nonneg j)
    have hjsq : j ^ 2 * (q : ℝ) ^ 2 = 1 := by nlinarith [hj]
    have hqnonneg : 0 ≤ (q : ℝ) := by positivity
    have hfacnonneg : 0 ≤ j ^ 2 * (q : ℝ) := mul_nonneg (sq_nonneg j) hqnonneg
    nlinarith [hfinal, hjsq, hfacnonneg, sq_nonneg δ]

end Landau.Sharp.Trace29
end
