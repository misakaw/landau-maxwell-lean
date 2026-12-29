module
public import Sharp.SplitHeat29ArcTime
public import Sharp.Pack29ArcCert
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
def rate (n j s u p R k L : ℝ) :=
  n*p^2*s^2*(((3+j*R/2)*n*L-5/2*(n+j*k*u)/s)/(1+j*R))

def price (s j c D M : ℝ) :=
  (s+(j-c)*D+c*M)/((s-c*D)*(s+j*D))

def gap (n j s u p R k h l v y : ℝ) :=
  2*(1+j*R)*(n*(k+h)+j*k^2)*l*v-
    n^2*p^2*s*(s*n*(6+j*R)*y-5*(n+j*k*u)*l*v)

def test (n j s u d p r k h l v y : ℝ) :=
  2*(d^2+j*r)*(n*(k+h)+j*k^2)*l*v-
    n^2*p^2*s*(s*n*(1+2*j)*(6*d^2+j*r)*y-5*(n+j*k*u)*l*v)

theorem gap_rate {n p R l v y : ℝ} (hn : 0 < n) (hR : 0 < 1+j*R) (hs : 0 < s)
    (hl : 0 < l) (hv : 0 < v) (hh : 0 ≤ gap n j s u p R k h l v y) :
    rate n j s u p R k (y/(l*v)) ≤ k+j*k^2/n+h := by
  have he : gap n j s u p R k h l v y = 2*n*(1+j*R)*l*v*
      (k+j*k^2/n+h-rate n j s u p R k (y/(l*v))) := by
    unfold gap rate
    field_simp
    ring
  rw [he] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

theorem gap_scale {x p r e l v y : ℝ} (he : e = (1+2*j)*x^2) (hx : 0 < x) (hj : 0 < j)
    (hv : 0 ≤ test (1+j) j s u x p r k h l v y) :
    0 ≤ gap (1+j) j s u (p/x) (r/x^2) k h (l/e) (v/e) (y/e) := by
  have hp : 0 < e := by rw [he]; positivity
  have hh : test (1+j) j s u x p r k h l v y =
      x^2*e^2*gap (1+j) j s u (p/x) (r/x^2) k h (l/e) (v/e) (y/e) := by
    unfold gap test
    field_simp
    rw [he]
    ring
  rw [hh] at hv
  exact nonneg_of_mul_nonneg_right hv (by positivity)

#print axioms gap_rate
#print axioms gap_scale

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
