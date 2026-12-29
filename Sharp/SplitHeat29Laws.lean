module
public import Sharp.SplitHeat29Leading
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

def b0 (j : ℝ) := (17280+11520*j)/34560
def b1 (j : ℝ) := (59220*j+5760*j^2-11520*j^3)/34560
def b2 (j : ℝ) := (-37080*j+60320*j^2+77760*j^3+21120*j^4+3840*j^5)/34560
def b3 (j : ℝ) := (16345*j-18120*j^2-30080*j^3-13440*j^4-2240*j^5)/34560
def b4 (j : ℝ) := (3072*j^2)/34560

def area (j z : ℝ) := b0 j*z+b1 j*z^2+b2 j*z^3+b3 j*z^4+b4 j*z^5

theorem major_eq (j z : ℝ) : major j z =
    b0 j + 2*b1 j*z + 3*b2 j*z^2 + 4*b3 j*z^3 + 5*b4 j*z^4 := by
  simp only [major,axial,p,C,B,V,W,A,D,Y,n,b0,b1,b2,b3,b4]
  ring

theorem area_derivative (j z : ℝ) : HasDerivAt (area j) (major j z) z := by
  have h := hasDerivAt_id' z
  have h0 := h.const_mul (b0 j)
  have h1 := (h.pow 2).const_mul (b1 j)
  have h2 := (h.pow 3).const_mul (b2 j)
  have h3 := (h.pow 4).const_mul (b3 j)
  have h4 := (h.pow 5).const_mul (b4 j)
  rw [major_eq]
  apply ((((h0.add h1).add h2).add h3).add h4).congr_deriv
  norm_num
  ring

#print axioms area_derivative
end Leading

end SplitHeat
end Dual
end
end Landau.Sharp
