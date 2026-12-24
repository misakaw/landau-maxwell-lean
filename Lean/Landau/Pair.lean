module

public import Landau.Quadratics
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# A plane estimate with no division by a Fisher energy

The two derivative terms and the mixed Hessian term are priced by
three quadratic inequalities. This proves the bound after the choice
w = -e/2 in (9), directly including the case τ = 0.
-/

namespace Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem two_by_two {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x^2 ≤ u*v)
    (s t : ℝ) : 0 ≤ s^2*u + 2*s*t*x + t^2*v := by
  rcases hv.eq_or_lt with h|h
  · rw [← h, mul_zero] at hx
    have h₀ : x = 0 := by nlinarith
    simpa [h₀, ← h] using mul_nonneg (sq_nonneg s) hu
  · apply (mul_le_mul_iff_left₀ h).mp
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg s), sq_nonneg (s*x + t*v)]

def price (A B : ℝ) : ℝ := (A-B)^2/(A*B)

def planeCost (q A B I H X Y N C : ℝ) : ℝ :=
  -(4/q) * (A*X + B*Y) - 4*A*B*N - (4/q)*(A-B)*(I-H-C)

structure PlaneBounds (I H X Y N C τ : ℝ) : Prop where
  x_nonneg : 0 ≤ X
  y_nonneg : 0 ≤ Y
  n_nonneg : 0 ≤ N
  t_nonneg : 0 ≤ τ
  cs1 : (I-H-C)^2 ≤ X * H
  cs2 : (I-H-C)^2 ≤ Y * I
  cs3 : C^2 ≤ N * τ

theorem plane_estimate {q A B I H X Y N C τ : ℝ}
    (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (hI : 0 ≤ I) (hH : 0 ≤ H)
    (h : PlaneBounds I H X Y N C τ) :
    planeCost q A B I H X Y N C ≤
      9/(16*q) * (price A B * (A*I + B*H)) +
      (2/q) * ((A-B)*(I-H)) + 1/(4*q^2) * (price A B * τ) := by
  have h₁ := two_by_two h.x_nonneg hH h.cs1 (8*A) (3*(A-B))
  have h₂ := two_by_two h.y_nonneg hI h.cs2 (8*B) (3*(A-B))
  have h₃ := two_by_two h.n_nonneg h.t_nonneg h.cs3 (4*q*A*B) (A-B)
  unfold planeCost price
  field_simp
  linarith only [mul_nonneg (mul_pos hB hq).le h₁,
    mul_nonneg (mul_pos hA hq).le h₂, h₃]

variable {d : ℕ} (M I : Fin d → ℝ)

def imbalance : ℝ := ∑ i, (1-M i)^2 / M i

def pricedRows : ℝ :=
  ∑ i, (∑ j, price (M i) (M j)) * (M i * I i)

/-- The convention here is to sum all ordered pairs, including the zero diagonal. -/
theorem differences (hm : ∑ i, M i = (d : ℝ)) :
    (∑ i, ∑ j, (M i-M j)*(I i-I j)) =
      2*(d : ℝ)*∑ i, (M i-1)*I i := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    one_mul, hm]
  ring

theorem price_sum (hm : ∑ i, M i = (d : ℝ)) (hp : ∀ i, 0 < M i) :
    (∑ i, ∑ j, price (M i) (M j)) = 2*(d:ℝ)*imbalance M := by
  let y (i : Fin d) := (M i-1)/M i
  have hg (i j : Fin d) : price (M i) (M j) = (M i-M j)*(y i-y j) := by
    have := hp i
    have := hp j
    unfold y price
    field_simp
    ring
  have ht (i : Fin d) : (M i-1)*y i = (1-M i)^2 / M i := by
    unfold y
    ring
  simp_rw [hg, differences M y hm, ht]
  rfl

theorem price_comm (x y : ℝ) : price x y = price y x := by
  unfold price
  rw [sub_sq_comm, mul_comm x y]

theorem price_bound (hm : ∑ i, M i = (d : ℝ)) (hp : ∀ i, 0 < M i) (i j : Fin d) :
    price (M i) (M j) ≤ (d : ℝ)*imbalance M := by
  have hn (k l : Fin d) : 0 ≤ price (M k) (M l) :=
    div_nonneg (sq_nonneg _) (mul_pos (hp _) (hp _)).le
  have hu := price_sum M hm hp
  by_cases h : i = j
  · subst j
    have hsum : 0 ≤ ∑ k, ∑ l, price (M k) (M l) :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hn k l
    rw [show price (M i) (M i) = 0 by simp [price]]
    linarith
  · have hj := Finset.single_le_sum (f := fun l => price (M i) (M l))
      (fun l _ => hn i l) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun l => price (M j) (M l))
      (fun l _ => hn j l) (Finset.mem_univ i)
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => ∑ l, price (M k) (M l))
      (Finset.subset_univ ({i,j} : Finset (Fin d)))
      (fun k _ _ => Finset.sum_nonneg fun l _ => hn k l)
    rw [Finset.sum_pair h] at ht
    rw [price_comm (M j) (M i)] at hi
    linarith only [hi,hj,ht,hu]

theorem price_rows :
    (∑ i, ∑ j, price (M i) (M j) * (M i*I i + M j*I j)) = 2 * pricedRows M I := by
  have h : (∑ i, ∑ j, price (M i) (M j) * (M j*I j)) =
      ∑ i, ∑ j, price (M i) (M j) * (M i*I i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [price_comm (M j) (M i)]
  simp only [mul_add, Finset.sum_add_distrib, h, pricedRows, Finset.sum_mul, two_mul]

end
end Landau.Coordinate
