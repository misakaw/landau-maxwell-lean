module

public import Landau.Coordinate

@[expose] public section

/-!
# Angular dissipation in a tangent hyperplane

A Euclidean representative of the angular Hessian is used, so the normal
direction can be removed before applying Cauchy–Schwarz. The normal, the
gradient and the Hessian can all vary from point to point.
-/

namespace Landau.Angular
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Arr (d : ℕ) := Fin d → Fin d → ℝ

def dot (v w : Vec d) : ℝ := ∑ i, v i * w i
def tensor (v w : Vec d) : Arr d := fun i j => v i * w j
def pair (A B : Arr d) : ℝ := ∑ i, ∑ j, A i j * B i j
def tr (A : Arr d) : ℝ := ∑ i, A i i
def ident (d : ℕ) : Arr d := fun i j => if i = j then 1 else 0
def proj (n : Vec d) : Arr d := fun i j => ident d i j - tensor n n i j

theorem pair_comm (A B : Arr d) : pair A B = pair B A := by
  simp [pair, mul_comm]

theorem pair_tensors (v w x y : Vec d) :
    pair (tensor v w) (tensor x y) = dot v x * dot w y := by
  unfold pair tensor dot
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_proj (A : Arr d) (n : Vec d) :
    pair A (proj n) = tr A - pair A (tensor n n) := by
  simp [pair, proj, mul_sub, Finset.sum_sub_distrib, ident, tr]

theorem proj_norm {n : Vec d} (hn : dot n n = 1) :
    pair (proj n) (proj n) = (d : ℝ)-1 := by
  have ht : tr (proj n) = (d:ℝ) - dot n n := by
    simp [tr, proj, ident, tensor, dot, Finset.sum_sub_distrib]
  rw [pair_proj, pair_comm (proj n), pair_proj, pair_tensors, ht]
  have h : tr (tensor n n) = dot n n := rfl
  rw [h,hn]
  ring

theorem pair_vanish {n : Vec d} {H : Arr d} (ht : ∀ i, ∑ j, H i j * n j = 0) :
    pair H (tensor n n) = 0 := by
  unfold pair tensor
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    _ = n i * ∑ j, H i j * n j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [ht, mul_zero]

theorem square_tensor (A B P : Arr d) (t s : ℝ) :
    0 ≤ pair A A + 2*t*pair A B + t^2*pair B B - 2*s*pair A P -
      2*s*t*pair B P + s^2*pair P P := by
  unfold pair
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  linarith only [sq_nonneg (A i j + t*B i j - s*P i j)]

structure Jet (d : ℕ) where
  n : Vec d
  g : Vec d
  H : Arr d

namespace Jet

variable (z : Jet d)
def V := dot z.g z.g
def D := tr z.H
def B := pair z.H z.H
def T := pair z.H (tensor z.g z.g)

structure Tangent : Prop where
  unit : dot z.n z.n = 1
  grad : dot z.g z.n = 0
  hess : ∀ i, ∑ j, z.H i j * z.n j = 0

theorem tangent_square (hz : z.Tangent) (q : ℝ) (hd : q = (d:ℝ)-1)
    (hq : 0 < q) (t : ℝ) :
    0 ≤ z.B + (2*t)*z.T + (t^2*(q-1)/q)*(z.V^2) -
      (1/q)*(z.D^2) - (2*t/q)*(z.D*z.V) := by
  have h := square_tensor z.H (tensor z.g z.g) (proj z.n) t ((z.D + t*z.V)/q)
  have h₁ : pair z.H (proj z.n) = z.D := by
    rw [pair_proj, pair_vanish hz.hess, sub_zero]
    rfl
  have h₂ : pair (tensor z.g z.g) (proj z.n) = z.V := by
    rw [pair_proj, pair_tensors, hz.grad, zero_mul, sub_zero]
    rfl
  rw [h₁,h₂,pair_tensors,proj_norm hz.unit,← hd] at h
  refine h.trans_eq ?_
  unfold B T V
  field_simp
  ring

end Jet

/-- Six scalar averages. V is the mean angular energy and R its second moment. -/
structure Moments where
  B : ℝ
  V : ℝ
  R : ℝ
  C : ℝ
  Y : ℝ
  T : ℝ

namespace Moments

variable (z : Moments) (q : ℝ)
def J := z.V/q
def K := 2/q^2 * (z.B + (q-1)*z.V)

structure Rules : Prop where
  div : z.Y + 2*z.T + z.R = 0
  bochner : z.B + (q-1)*z.V = z.C + 3*z.Y/2 + z.R/2
  jensen : z.V^2 ≤ z.R
  sq : ∀ t : ℝ, 0 ≤ z.B + (2*t)*z.T + (t^2*(q-1)/q)*z.R -
    (1/q)*z.C - (2*t/q)*z.Y

/-- Exact completion of the traceless Hessian square in Section 3. -/
theorem complete (hq : 2 ≤ q) (h : z.Rules q) :
    (4*q-1)/(4*(q+2)^2)*z.R ≤ z.B - z.V := by
  have hq' : 0 < q := by linarith
  have hq'' : 0 < q-1 := by linarith
  have hp : 0 < q+2 := by linarith
  have hc : z.C = z.B + (q-1)*z.V - 3*z.Y/2 - z.R/2 := by linarith only [h.bochner]
  have ht : z.T = -(z.Y + z.R)/2 := by linarith only [h.div]
  have hs := mul_nonneg (div_pos hq' hq'').le (h.sq (3/(2*(q+2))))
  rw [hc,ht] at hs
  apply sub_nonneg.mp
  refine hs.trans_eq ?_
  field_simp
  ring

/-- Equation (8). -/
theorem dissipation (hq : 2 ≤ q) (h : z.Rules q) :
    2*z.J q + Coordinate.k q * (z.J q)^2 ≤ z.K q := by
  have hp : 0 < q := by linarith
  have hs := mul_le_mul_of_nonneg_left (z.complete q hq h)
    (show 0 ≤ 2/q^2 by positivity)
  have hj := mul_le_mul_of_nonneg_left h.jensen
    (div_pos (Coordinate.k_pos hq) (sq_pos_of_pos hp)).le
  unfold K J
  unfold Coordinate.k at *
  have hp' : 0 < q+2 := by linarith
  field_simp at hs hj ⊢
  linarith only [hs,hj]

end Moments
end
end Landau.Angular
