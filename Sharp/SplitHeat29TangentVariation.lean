module
public import Sharp.SplitHeat29TangentBase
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

/-- Unit variations with respect to the least diffusivity. The subscript
C denotes the average over the transverse coordinates. -/
def Bc (t : ℝ) := Real.exp (-2*t)^2
def Bh (d : ℕ) (t : ℝ) := -order d * Bc t
def Vh (d : ℕ) (t : ℝ) := order d*(Bc t-thermalFactor d t)
def Vc (d : ℕ) (t : ℝ) := thermalFactor d t-Bc t
def Hh (d : ℕ) (t : ℝ) := 2*(thermalFactor d t-Vh d t)
def Hc (d : ℕ) (t : ℝ) := 2*(-beta d*thermalFactor d t-Vc d t)
def Jh (d : ℕ) (t : ℝ) :=
  (Real.exp (-2*t)-Real.exp (-(fast d)*t))/Axial.n (order d)
def Jc (d : ℕ) (t : ℝ) := Real.exp (-2*t)-beta d*Jh d t

def Yh (d : ℕ) (t : ℝ) := Orbit.clock.u t*(Hh d t-2*Bh d t)+t+Jh d t/2
def Yc (d : ℕ) (t : ℝ) := Orbit.clock.u t*(Hc d t-2*Bc t)+Jc d t/2
def slopeC (d : ℕ) (t : ℝ) := 1/2-Axial.n (order d)*Orbit.clock.u t
def Nh (d : ℕ) (t : ℝ) := Yh d t+2*Orbit.clock.u t*Bh d t
def Nc (d : ℕ) (t : ℝ) := Yc d t-slopeC d t*Bc t

def hotFloor (d : ℕ) (t v : ℝ) :=
  2*v*Nh d t-v^2*Vh d t+4*(Orbit.clock.u t)^2*Bh d t
def coldFloor (d : ℕ) (t v : ℝ) :=
  2*v*Nc d t-v^2*Vc d t+slopeC d t^2*Bc t

def Fh (d : ℕ) (t : ℝ) :=
  (order d+4*(order d+1)*Orbit.clock.u t)*thermalFactor d t + 2*t + Jh d t-order d
def Fc (d : ℕ) (t : ℝ) := 1/4-2*Axial.n (order d)*t

theorem clock_zero (T : ℝ) : Orbit.clock.u 0 = 0 ∧ Orbit.clock.c 0 = 1 :=
  ⟨(Orbit.clock_valid T).initial,by simp [Orbit.clock]⟩

theorem c_sq (t : ℝ) : (1+2*Orbit.clock.u t)^2*Bc t = 1 := by
  have he : 1+2*Orbit.clock.u t = Real.exp (2*t) := by simp only [Orbit.clock];ring
  rw [he,Bc,← mul_pow,← Real.exp_add]
  simp

theorem Fh_eq (d : ℕ) (t : ℝ) : hotFloor d t 1 = Fh d t := by
  unfold hotFloor Fh Nh Yh Hh Vh Bh
  linear_combination -order d * c_sq t

theorem Fh_zero (d : ℕ) : Fh d 0 = 0 := by
  simp [Fh,thermalFactor,Jh,(clock_zero 0).1]

#print axioms Fh_eq

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
