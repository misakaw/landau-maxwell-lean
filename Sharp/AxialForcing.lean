module
public import Sharp.AxialPolynomials
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

def A (q R x : ℝ) := an q R x / cap q R x
def D (q R x : ℝ) := dn q R x / (1-R)
def F (q R x : ℝ) := 4*(1-R)*(r x/2 + D q R x - A q R x)^2
def G (q R x : ℝ) :=
  2/q * (cap q R x*(r x/2 + A q R x - D q R x)^2 +
    (q+1)*u x^2*(r x/2 - 2*x - D q R x)^2 +
    (q+R)*(r x/2 - D q R x - dn q R x/(q+R))^2)
def U (q R T x : ℝ) :=
  (high q R x-drift q R x+moment q R T)/(low q R x*high q R x)-1/cap q R x
def V (q R T x : ℝ) :=
  (low q R x+(drift q R x-moment q R T)/q)/(low q R x*high q R x)-1/(1-R)
def L (q R x : ℝ) := (q+2)*x*u x/s x - A q R x - q*D q R x

variable {q R T x P Q P' Q' α : ℝ}

theorem supP (hC : 0 < cap q R x) (hE : 0 < 1-R) (h : 0 < fp q R x P Q P') :
    -4*P + 2*Q + F q R x < r x * P' := by
  have he : fp q R x P Q P' =
      (r x * P' - (-4*P + 2*Q + F q R x)) * (cap q R x ^ 2 * (1-R)) := by
    simp only [fp, F, D, A]
    field_simp
    ring
  rw [he] at h
  exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))

theorem supQ (hq : 0 < q) (hm : 0 < q+R) (hC : 0 < cap q R x)
    (hE : 0 < 1-R) (h : 0 < gq q R x P Q Q') :
    -2*n q*Q + 2*P/q + G q R x < r x * Q' := by
  have he : gq q R x P Q Q' =
      (r x * Q' - (-2*n q*Q + 2*P/q + G q R x)) * (cap q R x * (1-R)^2 * (q+R)) := by
    simp only [gq, G, D, A]
    field_simp
    ring
  rw [he] at h
  exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))

theorem gap_eq (hs : 0 < s x) (hC : 0 < cap q R x) (hE : 0 < 1-R) :
    gap q R x = L q R x * (s x * cap q R x * (1-R)) := by
  unfold gap L D A
  field_simp
  ring

end Axial

end
end Landau.Sharp
