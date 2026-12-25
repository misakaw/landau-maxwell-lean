module
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section
namespace Landau.Sharp
open Polynomial
set_option autoImplicit false
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A monic annihilator forces a scalar matrix sequence to vanish once
its finite initial segment vanishes. A need not be commutative. -/
theorem recurrence_zero (G : A) (v : A →ₗ[R] R) (P : R[X])
    (hm : P.Monic) (hn : P ≠ 1) (hP : aeval G P = 0)
    (h : ∀ i < P.natDegree, v (G^i) = 0) (n : ℕ) : v (G^n) = 0 := by
  have he := congrArg (aeval G) (modByMonic_add_div (X^n) P)
  rw [map_add, map_mul, hP, zero_mul, add_zero, map_pow, aeval_X] at he
  rw [← he, aeval_eq_sum_range' (natDegree_modByMonic_lt (X^n) hm hn), map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul, h i (Finset.mem_range.mp hi), smul_zero]

/-- In the truncated coefficient ring, β^p = 0. Divisibility of H(G)
by β and the first p deg H checks suffice to remove every Laurent pole.
For the moment calculation v sends a matrix M to the cleared row times
M times the initial column. -/
theorem removable_poles (G Z : A) (v : A →ₗ[R] R) (H : R[X]) {β : R} {p : ℕ}
    (hm : H.Monic) (hdeg : 0 < H.natDegree) (hp : 0 < p)
    (hβ : β^p = 0) (hG : aeval G H = β • Z)
    (h : ∀ i < p * H.natDegree, v (G^i) = 0) (n : ℕ) : v (G^n) = 0 := by
  apply recurrence_zero G v (H^p) (hm.pow p) _ _ _ n
  · intro he
    have h0 := hm.natDegree_pow p
    rw [he, natDegree_one] at h0
    exact (Nat.mul_pos hp hdeg).ne h0
  · rw [map_pow, hG, smul_pow, hβ, zero_smul]
  · rwa [hm.natDegree_pow p]

#print axioms recurrence_zero
#print axioms removable_poles
end Landau.Sharp
