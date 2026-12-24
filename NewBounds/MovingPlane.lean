module

public import Landau.HighVelocity

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

/-! A variable multiplier in the two-axis estimate. All divisions are by
positive temperatures, the dimension parameter and the angular weight.
No angular or translational score is divided out. -/

theorem plane {q A B I H X Y N C τ : ℝ} (b : ℝ)
    (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (hI : 0 ≤ I) (hH : 0 ≤ H)
    (h : PlaneBounds I H X Y N C τ) :
    planeCost q A B I H X Y N C ≤
      (1+b)^2/(4*q) * (price A B * (A*I + B*H)) +
      (4*b/q) * ((A-B)*(I-H)) + b^2/q^2 * (price A B * τ) := by
  have h₁ := two_by_two h.x_nonneg hH h.cs1 (4*A) ((1+b)*(A-B))
  have h₂ := two_by_two h.y_nonneg hI h.cs2 (4*B) ((1+b)*(A-B))
  have h₃ := two_by_two h.n_nonneg h.t_nonneg h.cs3 (2*q*A*B) (b*(A-B))
  unfold planeCost price
  field_simp
  linarith only [mul_nonneg (mul_pos hB hq).le h₁,
    mul_nonneg (mul_pos hA hq).le h₂, h₃]

variable {d : ℕ} {z : Slice d} {q : ℝ}

/-- R is any common upper bound on the pair prices. -/
theorem all_planes (h : z.Controls) (hq : 0 < q) (b R : ℝ)
    (hr : ∀ i j, price (z.M i) (z.M j) ≤ R) :
    (∑ i, ∑ j, z.cost q i j) / 2 ≤
      (1+b)^2/(4*q) * pricedRows z.M z.I +
      (4*b*(d:ℝ)/q) * (∑ i, (z.M i-1)*z.I i) + b^2*R*z.J q/q := by
  have hp (i j : Fin d) :
      z.cost q i j ≤
        (1+b)^2/(4*q) * (price (z.M i) (z.M j) * (z.M i*z.I i + z.M j*z.I j)) +
        (4*b/q) * ((z.M i-z.M j)*(z.I i-z.I j)) + b^2/q^2 * (R * z.tau i j) := by
    refine (plane b hq (h.temp i) (h.temp j) (h.fisher i) (h.fisher j)
      (h.planes i j)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hr i j) (h.planes i j).t_nonneg) (by positivity))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [price_rows,differences _ _ h.mass] at hs
  refine (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold Slice.J
  field_simp

def remainder (q b θ : ℝ) :=
  b^4*(q+1)^2/(4*q^4*(1-θ)*k q)

theorem absorb (hq : 2 ≤ q) (b ρ J : ℝ) {θ : ℝ} (hθ : θ < 1) :
    b^2*((q+1)/q*ρ)*J/q - (1-θ)*k q*J^2 ≤ remainder q b θ * ρ^2 := by
  have hq' : 0 < q := by linarith
  have ht : 0 < 1-θ := by linarith
  have hk := k_pos hq
  unfold remainder
  field_simp
  linarith only [sq_nonneg (b^2*(q+1)*ρ-2*q^2*(1-θ)*k q*J)]


/-- The diagonal and angular estimates with the new multiplier. -/
theorem moving (h : z.Controls) (hq : 2 ≤ q) (hd : q = (d:ℝ)-1)
    (hK : 2*z.J q + k q * (z.J q)^2 ≤ z.K)
    (b ρ : ℝ) {θ : ℝ} (hθ : θ < 1)
    (hr : ∀ i j, price (z.M i) (z.M j) ≤ (d:ℝ)/q*ρ) :
    z.phi q + 2*z.D q + θ*k q*(z.J q)^2 ≤
      -2*z.Q + (6-4*b)*((d:ℝ)/q)*z.Z + (1+b)^2/(4*q)*pricedRows z.M z.I +
      remainder q b θ * ρ^2 := by
  have hp : 0 < q := by linarith
  have hs := all_planes h hp b _ hr
  have ht := h.diagonal hp hd
  have hu := absorb hq b ρ (z.J q) hθ
  rw [show q+1 = (d:ℝ) by linarith] at hu
  have hz : (∑ i, (z.M i-1)*z.I i) = -z.Z := by
    unfold Slice.Z
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := h.temp i
    field_simp
    ring
  rw [hz,show 2*(d:ℝ)/q = 2*((d:ℝ)/q) by ring] at ht
  rw [hz,show 4*b*(d:ℝ)/q = 4*b*((d:ℝ)/q) by ring] at hs
  unfold Slice.phi Slice.D
  linarith only [hs,ht,hu,hK,h.loss]


end
end Landau.High.Better
