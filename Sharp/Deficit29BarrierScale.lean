module
public import Sharp.Deficit29BarrierCore
@[expose] public section
namespace Landau.Sharp
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The degree-eight Taylor jet with the regular-singular prefactor absorbed
into each monomial. -/
def deficit29ScaledTaylor (K p : ℕ) (S : ℝ) (M : Fin (K + 1) → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin (K + 1), M i * S ^ i.val * r ^ (p + i.val)

/-- Exact scaling identity for `r^p` times a degree-eight Taylor polynomial. -/
theorem deficit29_scaled_taylor_eq (K p : ℕ) (S : ℝ) (M : Fin (K + 1) → ℝ) (r : ℝ) :
    deficit29ScaledTaylor K p S M r =
      r ^ p * ∑ i : Fin (K + 1), M i * (S * r) ^ i.val := by
  unfold deficit29ScaledTaylor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow, pow_add]
  ring

/-- The exact derivative of the scaled polynomial jet. -/
theorem deficit29_scaled_taylor_hasDerivAt
    (K p : ℕ) (S : ℝ) (M : Fin (K + 1) → ℝ) (r : ℝ) :
    HasDerivAt (deficit29ScaledTaylor K p S M)
    (∑ i : Fin (K + 1),
        ((p + i.val : ℕ) : ℝ) * M i * S ^ i.val * r ^ (p + i.val - 1)) r := by
  unfold deficit29ScaledTaylor
  have hsum0 : HasDerivAt
      (∑ i : Fin (K + 1), fun x : ℝ => M i * S ^ i.val * x ^ (p + i.val))
      (∑ i : Fin (K + 1), ((p + i.val : ℕ) : ℝ) * M i * S ^ i.val * r ^ (p + i.val - 1)) r := by
    apply HasDerivAt.sum
    intro i hi
    have hp := hasDerivAt_pow (p + i.val) r
    convert hp.const_mul (M i * S ^ i.val) using 1
    ring
  convert hsum0 using 1
  ext x
  simp

/-- Multiplying the derivative by `r` removes the subtraction in the exponent. -/
theorem deficit29_scaled_taylor_euler
    (K p : ℕ) (S : ℝ) (M : Fin (K + 1) → ℝ) (r : ℝ) :
    r * deriv (deficit29ScaledTaylor K p S M) r =
      ∑ i : Fin (K + 1),
        ((p + i.val : ℕ) : ℝ) * M i * S ^ i.val * r ^ (p + i.val) := by
  have hd := (deficit29_scaled_taylor_hasDerivAt K p S M r).deriv
  rw [hd]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : p + i.val = 0
  · simp [hz]
  · have hsub : p + i.val - 1 + 1 = p + i.val := by omega
    have hpow : r * r ^ (p + i.val - 1) = r ^ (p + i.val) := by
      calc
        r * r ^ (p + i.val - 1) = r ^ (p + i.val - 1) * r := mul_comm _ _
        _ = r ^ (p + i.val - 1 + 1) := by rw [pow_succ]
        _ = r ^ (p + i.val) := by rw [hsub]
    calc
      r * (((p + i.val : ℕ) : ℝ) * M i * S ^ i.val * r ^ (p + i.val - 1)) =
          ((p + i.val : ℕ) : ℝ) * M i * S ^ i.val *
            (r * r ^ (p + i.val - 1)) := by ring
      _ = ((p + i.val : ℕ) : ℝ) * M i * S ^ i.val * r ^ (p + i.val) := by rw [hpow]

end
end Landau.Sharp
