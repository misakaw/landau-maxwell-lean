module
public import Sharp.SplitHeat29LineCharges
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
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem axis_scalar {q e m z B r l c x h g Y Z A D U V a b : ℝ} (I : ℝ)
    (hq : 0 < q) (he : 0 < e) (hm : 0 < m)
    (hA : a = A*z - x*h) (hD : b = D*e - x*g)
    (hU : 2*e*U = c*e+x*Y) (hV : 2*m*V = c*m+x*Z) :
    (r*(c*e+x*Y)^2/(2*e)+(1/q)*c^2/2*(q*l)*(z+B)+
       q*(l*(c*m+x*Z)^2/(2*m)+(1/q)*c^2/2*r*e)) +
      2*x*(c*(l-2*r)*(h-2*B) + q*(c*((1/q)*r-(1+1/q)*l)*g)) +
      (2*r*(2*(a-b)*c+4*(a-b)^2*I) +
        2*(a*(c*(l-2*r)) + q*b*(c*((1/q)*r-(1+1/q)*l)))) =
    raw (1/q) e z B m r (q*l) c x A D U V a b I := by
  have hu : r*(c*e+x*Y)^2/(2*e) = r*(2*e*U^2) := by rw [← hU];field_simp
  have hv : l*(c*m+x*Z)^2/(2*m) = l*(2*m*V^2) := by rw [← hV];field_simp
  rw [hu,hv,raw,hA,hD]
  field_simp
  ring

def E (d : ℕ) (t : ℝ) := 1-thermalFactor d t
def M (d : ℕ) (t : ℝ) := 1+thermalFactor d t/order d
def g (d : ℕ) (t : ℝ) := speed (order d) (thermalFactor d t)
def H (d : ℕ) (t : ℝ) := 2*Line.base d t - order d*g d t

def axialN (d : ℕ) (t x a b : ℝ) :=
  2*g d t + (a+2*b)/x

def sideN (d : ℕ) (t x r l a b v : ℝ) :=
  -2*g d t/order d +
    (v+2*b+2*(1/order d)*(b-a)+4*(1/order d)*(a-b)*r*(1/l))/x

theorem axis_heat {S : Scheme d} {r l : ℝ} (G : Profile)
    (hn : S.N t = axis k (2*g d t) (-2*g d t/order d))
    (hp : S.p t = axis k r l) :
    G.N S k t = axis k (axialN d t (S.u t) (G.speed t) (G.H t))
      (sideN d t (S.u t) r l (G.axial t) (G.H t) (G.D t)) := by
  funext i
  rw [Profile.N,hn,hp]
  simp only [adjusted,Pi.add_apply,Profile.demand,two,flux,axis,ite_true,Profile.diff]
  split
  · simp only [add_zero,axialN]
  rfl

#print axioms axis_scalar
#print axioms axis_heat

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
