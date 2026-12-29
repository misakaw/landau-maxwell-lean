module
public import Sharp.SplitHeat29RectangleThermal
public import Sharp.Pack29FlameEval
public import Sharp.SplitHeat29BandCold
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

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
/-- Dimensionless running fraction, terminal scale, reciprocal order
and transverse energy divided by the critical transverse scale. -/
structure Tray where
  x : ℝ
  y : ℝ
  j : ℝ
  w : ℝ

namespace Tray
variable (p : Tray)

structure Good : Prop where
  hx : p.x ∈ Ioc (0:ℝ) 1
  hy : p.y ∈ Ioc (0:ℝ) (1/10)
  hj : p.j ∈ Ioc (0:ℝ) (1/3)
  hw : p.w ∈ Icc (0:ℝ) (1/8)

def s : ℝ := p.x*p.y
def n : ℝ := 1+p.j
def u : ℝ := 1-p.s
def U : ℝ := 1-p.y
def width : ℝ := 2-p.s
def A : ℝ := p.n*p.w
def D : ℝ := p.y*p.A
def B0 : ℝ := p.A+2*p.y*p.U
def K (g : ℝ) : ℝ := 2*p.n-p.s*(2*p.n*(1+2*p.j)/3+p.s*g)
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
def P (a : ℝ) : ℝ := (p.r a)+(p.u^2-p.n*(p.J a))*(2*p.B0-1)^2/8
def L : ℝ := 2*p.u-p.U
def B : ℝ := p.U*(1-2*p.n*p.s)
def C : ℝ := p.B-p.L
def b : ℝ := 2*p.u*p.y-p.s*p.U
def v : ℝ := 2*p.u*p.U*p.s*(2*p.y-p.s)+p.D*p.U-p.b
def E (a : ℝ) : ℝ := p.s*p.v*(2*(p.r a)-(p.l a))
def H (g : ℝ) : ℝ := p.U-p.B*(p.m g)+2*p.s*p.u^2*p.U*(4*p.y-3*p.s)+p.D*p.U+p.s*p.b
def hr (g : ℝ) : ℝ := (-8*p.s*(p.D*p.u^2+p.n*(1-p.D)*(p.Z g))*p.U^2+4*p.s*p.n*(p.m g)*p.U^2+
        4*p.s^2*p.D*p.u^2*p.U^2-2*p.s*p.b*p.U+p.U^2*(p.h g)+4*p.s*p.v^2)
def cr (g : ℝ) : ℝ := (-4*p.s*(1-p.D)*((3+p.j)*p.u^2-p.n*(1+p.n)*(p.Z g))*p.U^2+
        4*p.s^2*(1-p.D)*p.u^2*p.U^2+2*p.s*p.v*p.U+p.U^2*(1-p.D*p.u^2-(1-p.D)*(p.Z g)))
def base : ℝ := p.L^2+p.u^2*p.U^2*(1-8*p.s+4*p.s^2)-2*p.s*p.b*p.U
def tax (a : ℝ) : ℝ := p.U^2*(1-p.j)*p.D*(p.P a)*p.s*(2+p.s+p.s^2)*(2+p.y*p.w)
def small (g a : ℝ) : ℝ := ((p.l a)*(2*p.L*p.B-p.L^2)*(p.m g)+2*p.L*(p.E a)+(p.r a)*(p.hr g)+(p.l a)*(p.cr g)+(p.e a)*p.base+(p.tax a))

def first (g a : ℝ) := p.C*p.R g*p.l a+p.E a

def second (g a : ℝ) := p.C*(p.j-p.D)*p.R g*p.l a+p.j*p.E a

def total (g a : ℝ) :=
  p.r a*(p.H g)^2/p.h g + p.small g a +
    p.j*(1-p.j)*((p.first g a)^2/(p.M g*p.l a)) +
      (p.second g a)^2/(p.N g*p.l a)

def Enough (g a : ℝ) : Prop :=
  p.U^2*p.total g a ≤ 2*p.u^6*charge p.x p.y p.j p.w

end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
