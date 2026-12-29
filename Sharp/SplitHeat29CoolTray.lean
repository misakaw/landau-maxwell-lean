module
public import Sharp.SplitHeat29RectangleThermal
public import Sharp.Pack29CoolEval
public import Sharp.SplitHeat29BandMix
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

namespace Cool
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreCool
/-- Dimensionless running fraction, terminal scale, reciprocal order
and minimum diffusivity. -/
structure Tray where
  x : ℝ
  y : ℝ
  j : ℝ
  w : ℝ

namespace Tray
variable (p : Tray)

structure Good : Prop where
  hx : p.x ∈ Ioc (0:ℝ) 1
  hy : p.y ∈ Icc (1/3:ℝ) (1/2)
  hj : p.j ∈ Ioc (0:ℝ) (1/3)
  hw : p.w ∈ Icc (0:ℝ) (1/4)

def s : ℝ := p.x*p.y
def n : ℝ := 1+p.j
def u : ℝ := 1-p.s
def U : ℝ := 1-p.y
def width : ℝ := 2-p.s
def D : ℝ := p.w
def B0 : ℝ := (5+12*p.y+6*p.j+25*p.D)/20
def C0 : ℝ := 4*p.D
def C1 : ℝ := 6*p.y+p.j-7*p.D
def K (g : ℝ) : ℝ := 2*p.n-p.s*(2*p.n*(1+2*p.j)/3+p.s*(g-p.j*p.j/2+p.s/16))
def Z (g : ℝ) : ℝ := p.s*(p.width-p.s*(p.K g))
def R (g : ℝ) : ℝ := p.u^2-p.j*(p.Z g)
def m (g : ℝ) : ℝ := (1-p.D)*(p.R g)
def h (g : ℝ) : ℝ := 1-(p.m g)
def M (g : ℝ) : ℝ := 1+p.j*(p.R g)
def N (g : ℝ) : ℝ := 1+(p.j-p.D)*(p.R g)
def J (a : ℝ) : ℝ := (p.y-p.s)*(p.u-p.j*(p.y-p.s)*a/4)
def e (a : ℝ) : ℝ := (p.J a)*(1-p.B0)
def r (a : ℝ) : ℝ := p.u^2-(p.e a)
def l (a : ℝ) : ℝ := p.u^2*p.B0+p.j*(p.e a)
def P (a : ℝ) : ℝ := p.r a
def L : ℝ := 2*p.u-p.U
def B : ℝ := p.U*(1-2*p.n*p.s)
def C : ℝ := p.B-p.L
def b : ℝ := 2*p.u*p.y-p.s*p.U
def v : ℝ := p.u*p.s*p.B0+2*p.u*p.U*(p.y-p.s)*(p.C0+p.s*p.C1)-p.b
def E (a : ℝ) : ℝ := p.s*p.v*(2*(p.r a)-(p.l a))
def H (g : ℝ) : ℝ := p.U-p.B*(p.m g)+2*p.u^2*(p.s*p.B0+p.U*((p.y-2*p.s)*p.C0+p.s*(2*p.y-3*p.s)*p.C1))+p.s*p.b
def hr (g : ℝ) : ℝ := (-8*p.s*(p.D*p.u^2+p.n*(1-p.D)*(p.Z g))*p.U^2+4*p.s*p.n*(p.m g)*p.U^2+
        4*p.s^2*p.D*p.u^2*p.U^2-2*p.s*p.b*p.U+p.U^2*(p.h g)+4*p.s*p.v^2)
def cr (g : ℝ) : ℝ := (-4*p.s*(1-p.D)*((3+p.j)*p.u^2-p.n*(1+p.n)*(p.Z g))*p.U^2+
        4*p.s^2*(1-p.D)*p.u^2*p.U^2+2*p.s*p.v*p.U+p.U^2*(1-p.D*p.u^2-(1-p.D)*(p.Z g)))
def base : ℝ := p.L^2+p.u^2*p.U^2*(1-8*p.s+4*p.s^2)-2*p.s*p.b*p.U
def taxNum (a : ℝ) : ℝ := p.U^2*(1-p.j)*p.D*(p.P a)*p.s*(2-p.s)*(2*p.n+p.D)
def tax (a : ℝ) : ℝ := p.taxNum a/p.n
def plain (g a : ℝ) : ℝ := ((p.l a)*(2*p.L*p.B-p.L^2)*(p.m g)+2*p.L*(p.E a)+(p.r a)*(p.hr g)+(p.l a)*(p.cr g)+(p.e a)*p.base)
def small (g a : ℝ) : ℝ := p.plain g a+p.tax a

def first (g a : ℝ) := p.C*p.R g*p.l a+p.E a

def second (g a : ℝ) := p.C*(p.j-p.D)*p.R g*p.l a+p.j*p.E a

def total (g a : ℝ) :=
  p.r a*(p.H g)^2/p.h g + p.small g a +
    p.j*(1-p.j)*((p.first g a)^2/(p.M g*p.l a)) +
      (p.second g a)^2/(p.N g*p.l a)

def Enough (g a : ℝ) : Prop :=
  p.U^2*p.total g a ≤ 2*p.u^6*charge p.x p.y p.j p.w

end Tray

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
