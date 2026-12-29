module
public import Sharp.Veil29FiniteScaleIdentity
@[expose] public section
namespace Landau.Sharp
open Finset
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Pointwise finite-mixture derivative estimate in physical scales. The two
posterior distributions may differ; only the coupled label scales enter the
right side. -/
theorem finite_posterior_path_derivative_sq_le
    {n : ℕ} (p q w v delta : Fin n → ℝ) (x c : ℝ)
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1)
    (hw : ∀ i, Real.sqrt c ≤ w i) (hv : ∀ i, Real.sqrt c ≤ v i) :
    (∑ i, p i *
      (2 * x * delta i / (w i)^3 +
        delta i / w i * ((x / w i)^2 - 1) *
          (-x / (w i)^2 + x / 2 *
            ((∑ j, p j / (w j)^2) + (∑ j, q j / (v j)^2))))) ^ 2 ≤
      ∑ i, p i * (delta i ^ 2 / c ^ 2 *
        ((x / w i)^2 * envelope ((x / w i)^2))) := by
  let nrm : Fin n → ℝ := fun i => x / w i
  let ac : Fin n → ℝ := fun i => c / (w i)^2
  let bc : ℝ := c / 2 * ((∑ j, p j / (w j)^2) + (∑ j, q j / (v j)^2))
  have hcpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hcpos (hw i)
  have hvpos : ∀ i, 0 < v i := fun i => lt_of_lt_of_le hcpos (hv i)
  have hw2 : ∀ i, c ≤ (w i)^2 := by
    intro i
    nlinarith [sq_nonneg (w i - Real.sqrt c), Real.sq_sqrt hc.le, hw i]
  have hv2 : ∀ i, c ≤ (v i)^2 := by
    intro i
    nlinarith [sq_nonneg (v i - Real.sqrt c), Real.sq_sqrt hc.le, hv i]
  have ha0 : ∀ i, 0 ≤ ac i := by
    intro i
    dsimp [ac]
    positivity
  have ha1 : ∀ i, ac i ≤ 1 := by
    intro i
    dsimp [ac]
    rw [div_le_one (sq_pos_of_pos (hwpos i))]
    exact hw2 i
  have hwp : (∑ i, p i / (w i)^2) ≤ 1 / c := by
    calc
      ∑ i, p i / (w i)^2 = ∑ i, p i * ((w i)^2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ ∑ i, p i * c⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have ht : ((w i)^2)⁻¹ ≤ c⁻¹ := by
          rw [inv_le_inv₀ (sq_pos_of_pos (hwpos i)) hc]
          exact hw2 i
        exact mul_le_mul_of_nonneg_left ht (hp i)
      _ = 1 / c := by rw [← Finset.sum_mul, hpSum]; ring
  have hvp : (∑ i, q i / (v i)^2) ≤ 1 / c := by
    calc
      ∑ i, q i / (v i)^2 = ∑ i, q i * ((v i)^2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ ∑ i, q i * c⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have ht : ((v i)^2)⁻¹ ≤ c⁻¹ := by
          rw [inv_le_inv₀ (sq_pos_of_pos (hvpos i)) hc]
          exact hv2 i
        exact mul_le_mul_of_nonneg_left ht (hq i)
      _ = 1 / c := by rw [← Finset.sum_mul, hqSum]; ring
  have hb0 : 0 ≤ bc := by
    have hwp0 : 0 ≤ ∑ i, p i / (w i)^2 :=
      Finset.sum_nonneg fun i hi => div_nonneg (hp i) (sq_nonneg (w i))
    have hvp0 : 0 ≤ ∑ i, q i / (v i)^2 :=
      Finset.sum_nonneg fun i hi => div_nonneg (hq i) (sq_nonneg (v i))
    dsimp [bc]
    exact mul_nonneg (div_nonneg hc.le (by norm_num)) (add_nonneg hwp0 hvp0)
  have hb1 : bc ≤ 1 := by
    dsimp [bc]
    have hsum := add_le_add hwp hvp
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ c / 2)
    have heq : c / 2 * (1 / c + 1 / c) = (1:ℝ) := by
      field_simp [hc.ne']
      norm_num
    exact hmul.trans_eq heq
  have hid := finite_scale_derivative_identity p q w v delta x c hc.ne'
    (fun i => (hwpos i).ne')
  have hj := finite_weighted_scaled_bracket_sq_le p nrm ac (fun i => delta i / c) bc hp hpSum
    ha0 ha1 hb0 hb1
  have hEq :
      (∑ i, p i *
        (2 * x * delta i / (w i)^3 +
          delta i / w i * ((x / w i)^2 - 1) *
            (-x / (w i)^2 + x / 2 *
              ((∑ j, p j / (w j)^2) + (∑ j, q j / (v j)^2))))) =
      ∑ i, p i * (delta i * nrm i / c *
        (ac i * (3 - nrm i^2) + bc * (nrm i^2 - 1))) := by
    simpa [nrm, ac, bc, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hid
  rw [hEq]
  have hj' := hj
  have hleftEq : (∑ i, p i * (delta i * nrm i / c *
        (ac i * (3 - nrm i^2) + bc * (nrm i^2 - 1)))) =
      ∑ i, p i * (delta i / c * nrm i *
        (ac i * (3 - nrm i^2) + bc * (nrm i^2 - 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ i, p i * (delta i * nrm i / c *
      (ac i * (3 - nrm i^2) + bc * (nrm i^2 - 1)))) ^ 2 ≤
      ∑ i, p i * ((delta i / c)^2 *
        (nrm i^2 * envelope (nrm i^2))) := by
          rw [hleftEq]
          simpa [mul_assoc] using hj'
    _ = ∑ i, p i * (delta i ^ 2 / c ^ 2 *
        (nrm i^2 * envelope (nrm i^2))) := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [hc.ne']
    _ = ∑ i, p i * (delta i ^ 2 / c ^ 2 *
        ((x / w i)^2 * envelope ((x / w i)^2))) := by
      simp [nrm]

end Veil29
end
end Landau.Sharp
