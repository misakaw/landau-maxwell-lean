module
public import Sharp.Coupon28Debit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Leading
variable {j z : ℝ}

/-- Scaled time is z=t/T. These formulas concern the first-order
comparison, with j the reciprocal of the transverse dimension.
The two heat profiles in these units are z²(11-5z) and z(4-2z). -/
def n (j : ℝ) := 1+j
def A (j z : ℝ) := (1-2*(n j+1)/3)*n j*z+(11-5*z)/8
def D (j z : ℝ) := (1/2-n j)*n j*z+(2-z)/2
def W (j z : ℝ) := (3/2-n j)*n j*z+(30-19*z)/8
def Y (j z : ℝ) := (1-2*j)*n j*z+2-2*z
def B (z : ℝ) := 4-2*z
def V (j z : ℝ) := n j*z+D j z-A j z
def C (j z : ℝ) := j*z*B z/6
def p (j z : ℝ) := 1/4+j*(1-z)/6
def axial (j z : ℝ) :=
  8*z*((W j z-A j z)^2+(V j z)^2) - 8*z*B z*V j z + 2*z*B z^2*(1+n j)
def cost (j z : ℝ) :=
  j*axial j z/24+8*n j^2*j*z^2*p j z+
    p j z*((-n j*z-D j z)^2+(Y j z-D j z-C j z/p j z)^2)

def major (j z : ℝ) :=
  j*axial j z/24+8*n j^2*j*z^2*p j z+
    p j z*((-n j*z-D j z)^2+(Y j z-D j z)^2)-
    2*(Y j z-D j z)*C j z+4*C j z^2

def budget (j : ℝ) := n j/2+2*(n j+1)*n j*j/3

theorem p_ge (hj : 0 ≤ j) (hz : z ≤ 1) : 1/4 ≤ p j z := by
  unfold p
  linarith only [mul_nonneg hj (sub_nonneg.mpr hz)]

theorem cost_le (hj : 0 ≤ j) (hz : z ≤ 1) : cost j z ≤ major j z := by
  have hp := p_ge hj hz
  have hp' : 0 < p j z := by linarith
  have he : cost j z =
      major j z - (4*p j z-1)*C j z^2/p j z := by
    unfold cost major
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (div_nonneg
    (mul_nonneg (by linarith only [hp]) (sq_nonneg _)) hp'.le)

#print axioms cost_le
end Leading

end SplitHeat
end Dual
end
end Landau.Sharp
