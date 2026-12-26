module
public import Sharp.PositiveEnvelope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

def r (x : ℝ) := 1-x
def u (x : ℝ) := r x ^ 2
def s (x : ℝ) := 1-u x
def n (q : ℝ) := 1+1/q
def cap (q R x : ℝ) := 1+q*R-(q+1)*u x ^ 2
def an (q R x : ℝ) := 2*(q+1)*x*(u x ^ 2-R)
def dn (q R x : ℝ) := 2*n q*x*R
def drift (q R x : ℝ) := (u x-R)/(2*n q-1)
def moment (q R T : ℝ) := (T-R)/(n q-1)
def low (q R x : ℝ) := s x-drift q R x
def high (q R x : ℝ) := s x+drift q R x/q

def fp (q R x P Q P' : ℝ) :=
  let C := cap q R x
  let E := 1-R
  let f := (r x/2*C-an q R x)*E + dn q R x*C
  (r x*P'+4*P-2*Q)*C^2*E-4*f^2

def gq (q R x P Q Q' : ℝ) :=
  let C := cap q R x
  let E := 1-R
  let m := q+R
  let g := (r x/2*C+an q R x)*E-dn q R x*C
  let L := (r x/2-2*x)*E-dn q R x
  let J := (r x/2*E-dn q R x)*m-dn q R x*E
  (r x*Q'+2*n q*Q-2*P/q)*C*E^2*m-2*(m*g^2+(q+1)*u x^2*m*L^2*C+J^2*C)/q

def gap (q R x : ℝ) :=
  (q+2)*x*u x*cap q R x*(1-R)-s x*(an q R x*(1-R)+q*dn q R x*cap q R x)

def delta (q R T x P Q α : ℝ) :=
  let a := low q R x
  let b := high q R x
  let C := cap q R x
  let E := 1-R
  let B := drift q R x
  let M := moment q R T
  let U := ((b-B+M)*C-a*b)*P
  let V := ((a+(B-M)/q)*E-a*b)*Q
  gap q R x^2*a*b-s x^2*C*E*(E*U/α+q^2*C*V/(1-α))

def P2 (x : ℝ) := x^4 * envelopeP2 x
def Q2 (x : ℝ) := x^3 * envelopeW2 x
def P3 (x : ℝ) := x^4 * envelopeP3 x
def Q3 (x : ℝ) := x^3 * envelopeW3 x
def dP2 (x : ℝ) := 4*x^3*envelopeP2 x + x^4*(-22 + 92*x - 147*x^2)
def dQ2 (x : ℝ) := 3*x^2*envelopeW2 x + x^3*(-40 + 154*x - 261*x^2)
def dP3 (x : ℝ) := 4*x^3*envelopeP3 x + x^4*(-535/100 + 134/10*x - 18*x^2)
def dQ3 (x : ℝ) := 3*x^2*envelopeW3 x + x^3*(-116/10 + 23*x - 24*x^2)

/-- Both endpoint tests control an affine function on the entire interval. -/
theorem horner_bound {y b t m : ℝ} (hy : 0 ≤ y) (hb : y ≤ b) (hm : m ≤ t)
    (a l : ℝ) (h₀ : l ≤ a) (h₁ : l ≤ a + b*m) : l ≤ a + y*t := by
  have h : l ≤ a + y*m := by
    rcases le_total 0 m with hp|hp
    · exact h₀.trans (le_add_of_nonneg_right (mul_nonneg hy hp))
    · exact h₁.trans (add_le_add_right (mul_le_mul_of_nonpos_right hb hp) _)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm hy) _)

end Axial

end
end Landau.Sharp
