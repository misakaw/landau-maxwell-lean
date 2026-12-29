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

namespace BeamModel

/-- Here P is the sum of the transverse adjoint weights, j the
reciprocal transverse dimension and I the mean transverse information.
The formula is polynomial after expressing the two heat demands as
2 E U and 2 M V, respectively. -/
def raw (j E C B M r P c X A D U V a b I : ℝ) :=
  r*(2*E*U^2+c^2*E/2) + P*(2*M*V^2+j*c^2*(C+B)/2) +
    2*c*((j*P-2*r)*(A*C-2*X*B)+(r-(1+j)*P)*D*E) +
    2*r*(2*(a-b)*c+4*(a-b)^2*I)

def floorRate (j E C B r P c X A D h g mh mc da db : ℝ) :=
  (4*r-2*j*P)*(A^2*C+4*X^2*B)+(2*(1+j)*P-2*r)*D^2*E +
    r*(2*A*(c*h+X*(2*mh-4*h)+da)-2*h*A^2+8*X*(c-2*X)*B) +
    P*(2*D*(c*g+X*(2*mc-4*g)+db)-2*g*D^2)

def hot (E c A D U a b I : ℝ) :=
  2*E*((U-A)^2+(c/2+D-A)^2)+8*(a-b)*(c/2+D-A)+8*(a-b)^2*I

def cold (j C B M c X A D V : ℝ) :=
  2*M*(V-D)^2+2*j*C*(c/2+A-D)^2+2*j*B*(c/2-2*X-D)^2

/-- The exact projection identity for a law initially supported on a line.
Only the algebra of the rates is asserted here. -/
theorem project (j E C B M r P c X A D U V a b I h g mh mc da db : ℝ)
    (hm : M = (1-j)*E+j*(C+B)) (hh : h = 2*(E-C)) (hg : g = 2*(M-E))
    (hu : mh = 2*g) (hv : mc = 2*j*(h-2*B)+2*(1-j)*g)
    (ha : a = A*C-X*h) (hb : b = D*E-X*g)
    (hU : 2*E*U = c*E+X*mh+da+2*b)
    (hV : 2*P*M*V = P*(c*M+X*mc+db+2*b+2*j*(b-a))+4*r*(a-b)) :
    raw j E C B M r P c X A D U V a b I -
      floorRate j E C B r P c X A D h g mh mc da db =
    r*hot E c A D U a b I+P*cold j C B M c X A D V := by
  subst a b mh mc h g M
  unfold raw floorRate hot cold
  linear_combination 2*r*A*hU + 2*D*hV

#print axioms project
end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
