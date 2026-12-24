module

public import Landau.Pair

@[expose] public section

/-!
# From (5) and the spherical estimate to (10)

Use all ordered coordinate pairs with a factor 1/2. Diagonal pairs carry
zero angular and off-diagonal Hessian energy. The nonnegative loss
accounts for the derivatives transverse to each coordinate plane.
-/

namespace Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

def k (q : ℝ) := (4*q-1)/(2*(q+2)^2)

theorem k_pos {q : ℝ} (hq : 2 ≤ q) : 0 < k q := by
  have h : 0 < 4*q-1 := by linarith
  have h' : 0 < q+2 := by linarith
  unfold k
  positivity

theorem angular_optimization (r J : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    r * J / (4*q) - 7/8 * k q * J^2 ≤ r^2 / (56*q^2*k q) := by
  have hq' : 0 < q := by linarith
  have hk := k_pos hq
  field_simp
  linarith only [sq_nonneg (r - 7*q*k q*J)]

structure Slice (d : ℕ) where
  M : Fin d → ℝ
  I : Fin d → ℝ
  diag : Fin d → ℝ
  grad : Fin d → Fin d → ℝ
  off : Fin d → Fin d → ℝ
  mixed : Fin d → Fin d → ℝ
  tau : Fin d → Fin d → ℝ
  K : ℝ
  loss : ℝ

namespace Slice

variable {d : ℕ} (z : Slice d) (q : ℝ)

def x (i : Fin d) : ℝ := z.M i * z.I i - 1
def J := (∑ i, ∑ j, z.tau i j) / (2*q)
def D := z.J q + ∑ i, z.x i
def Z := ∑ i, ((1-z.M i)/z.M i) * (z.M i*z.I i)
def Q := ∑ i, z.x i ^ 2
def radius := (d:ℝ) * imbalance z.M
def b (i : Fin d) := (6*(d:ℝ)-(4*(d:ℝ)+2)*z.M i)/q
def cost (i j : Fin d) :=
  planeCost q (z.M i) (z.M j) (z.I i) (z.I j) (z.grad i j)
    (z.grad j i) (z.off i j) (z.mixed i j)
def phi := (∑ i, (z.b q i * z.I i - 2*z.M i^2*z.diag i))
  - z.K + (∑ i, ∑ j, z.cost q i j)/2 - z.loss

/-- Nonnegative squares and the Cauchy inequalities resulting from (7). -/
structure Controls : Prop where
  mass : ∑ i, z.M i = (d:ℝ)
  temp : ∀ i, 0 < z.M i
  fisher : ∀ i, 0 ≤ z.I i
  diag : ∀ i, z.I i^2 ≤ z.diag i
  loss : 0 ≤ z.loss
  planes : ∀ i j, PlaneBounds (z.I i) (z.I j) (z.grad i j) (z.grad j i)
    (z.off i j) (z.mixed i j) (z.tau i j)

variable {z q}

theorem Controls.sum_planes (h : z.Controls) (hq : 0 < q) :
    (∑ i, ∑ j, z.cost q i j) / 2 ≤
      9/(16*q) * pricedRows z.M z.I +
      (2*(d:ℝ)/q) * (∑ i, (z.M i-1)*z.I i) + z.radius * z.J q / (4*q) := by
  have hp (i j : Fin d) :
      z.cost q i j ≤
        9/(16*q) * (price (z.M i) (z.M j) * (z.M i*z.I i + z.M j*z.I j)) +
        (2/q) * ((z.M i-z.M j)*(z.I i-z.I j)) + 1/(4*q^2) * (z.radius * z.tau i j) := by
    refine (plane_estimate hq (h.temp i) (h.temp j) (h.fisher i) (h.fisher j)
        (h.planes i j)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (price_bound z.M h.mass h.temp i j) (h.planes i j).t_nonneg)
      (by positivity))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [price_rows, differences _ _ h.mass] at hs
  refine (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold J
  field_simp

theorem Controls.diagonal (h : z.Controls) (hq : 0 < q) (hd : q = (d:ℝ)-1) :
    (∑ i, (z.b q i * z.I i - 2*z.M i^2*z.diag i)) +
      2*(∑ i, z.x i) + (2*(d:ℝ)/q) * (∑ i, (z.M i-1)*z.I i) ≤
      -2*z.Q + (4*((d:ℝ)/q))*z.Z := by
  unfold Z Q
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := h.temp i
  calc
    _ ≤ z.b q i * z.I i - 2*z.M i^2*z.I i^2 + 2*z.x i +
        (2*(d:ℝ)/q)*((z.M i-1)*z.I i) := by
      have h₀ := mul_le_mul_of_nonneg_left (h.diag i)
        (show 0 ≤ 2*z.M i^2 by positivity)
      linarith only [h₀]
    _ = _ := by
      unfold b x
      field_simp
      rw [hd]
      ring

/-- Estimate (10) with the maximum price already bounded by dS. -/
theorem estimate_ten (h : z.Controls) (hq : 2 ≤ q) (hd : q = (d:ℝ)-1)
    (hK : 2*z.J q + k q * (z.J q)^2 ≤ z.K) :
    z.phi q + 2*z.D q + k q/8 * (z.J q)^2 ≤
      -2*z.Q + (4*((d:ℝ)/q))*z.Z + 9/(16*q) * pricedRows z.M z.I +
        z.radius^2/(56*q^2*k q) := by
  have hp : 0 < q := by linarith
  have hs := h.sum_planes hp
  have ht := h.diagonal hp hd
  have hu := angular_optimization z.radius (z.J q) hq
  unfold phi D
  linarith only [hs,ht,hu,hK,h.loss]

end Slice
end
end Landau.Coordinate
