module
public import Sharp.SplitHeat29WingPrices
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

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
namespace Tray
variable (p : Tray)

def q := 1/p.j
def c := 1/p.u
def X := p.s/(2*p.u)
def zz (g : ℝ) := p.Z g/p.u^2
def α := p.s^2*(2*p.y-p.s)+(4*p.D+p.n*p.s)/3*p.X
def β := p.s*(p.y/p.U-p.X)
def α' := 2*p.s*p.u*(4*p.y-3*p.s)+(4*p.D+p.n*p.s)/3*p.c+p.n*p.s/3
def V := p.α-p.β
def lead := 2/p.U-p.c
def slope := p.c*(1-2*p.n*p.s)
def gap := p.slope-p.lead
def rr (a : ℝ) := p.norm*p.r a
def ll (a : ℝ) := p.norm*p.l a
def extra (a : ℝ) := p.norm*p.e a
def sup (a : ℝ) := p.norm*p.P a
def anchor := p.U^2/(p.u*p.y^2)
def η (a : ℝ) := 2*p.V*(2*p.rr a/p.ll a-1)
def heat (g : ℝ) := p.c-p.slope*p.m g+p.α'+2*p.β
def rest (g a : ℝ) :=
  p.j*(1-p.j)*(p.gap*p.R g+p.η a)^2/p.M g+
    (p.gap*(p.j-p.D)*p.R g+p.j*p.η a)^2/p.N g
def meanCost (g a : ℝ) := (2*p.lead*p.slope-p.lead^2)*p.m g+2*p.lead*p.η a

def hotRate (g : ℝ) :=
  -4*p.s*(p.D+p.n*(1-p.D)*p.zz g) + 2*p.s*p.n*p.m g*p.c^2 +
    2*p.s^2*p.D-2*p.c*p.β+p.c^2*(1-p.m g)/2+8*p.V^2/p.s

def coldRate (g : ℝ) :=
  -2*p.s*(1-p.D)*(3+p.j-p.n*(1+p.n)*p.zz g)+2*p.s^2*(1-p.D)+
    2*p.c*p.V+(p.c^2-p.D-(1-p.D)*p.zz g)/2

def baseRate := p.lead^2/2-4*p.s+2*p.s^2-2*p.c*p.β+1/2

def surcharge (a t : ℝ) :=
  p.c^2/2*(1-p.j)*p.D*p.sup a*t*(8+4*p.y*p.w)

def raw (g a t : ℝ) :=
  p.rr a*(p.heat g)^2/(2*p.h g) + p.ll a/2*(p.meanCost g a+p.rest g a) +
    p.rr a*p.hotRate g+p.ll a*p.coldRate g+p.extra a*p.baseRate+p.surcharge a t

def cap := p.s*(2+p.s+p.s^2)/4
def book := p.u*charge p.x p.y p.j p.w/(p.y^2*p.B0*p.U^2)

def zh := p.q*(p.n-p.D)
def zc := p.q*p.D
def meanRate (a : ℝ) :=
  p.s^2*((4*p.rr a-2*p.ll a)*p.zh + (2*p.n*p.ll a-2*p.j*p.rr a)*p.zc)
    + 4*p.s*p.u*(p.rr a*p.zh+p.ll a*p.zc)

def price (a : ℝ) := p.meanRate a+p.q*p.anchor*p.baseRate+p.book

end Tray

namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem rr_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.rr a :=
  mul_pos hp.norm_pos (hp.prices ha).1

theorem ll_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.ll a :=
  mul_pos hp.norm_pos (hp.prices ha).2

theorem sup_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.sup a :=
  mul_pos hp.norm_pos ((hp.prices ha).1.trans_le (hp.top ha).1)

theorem ll_eq (a : ℝ) : p.q*(p.ll a-p.anchor) = p.extra a := by
  have he : p.norm*(p.u^2*p.B0) = p.anchor := by
    have := hp.u0
    have := hp.B0pos
    have := hp.y0
    unfold norm anchor
    field_simp
  have := hp.hj.1
  rw [ll,l,mul_add,he]
  unfold extra q
  field_simp
  ring

theorem lead_eq : p.lead = p.L/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold lead L c
  field_simp

theorem slope_eq : p.slope = p.B/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold slope B c
  field_simp

theorem gap_eq : p.gap = p.C/(p.u*p.U) := by
  rw [gap,hp.slope_eq,hp.lead_eq,← sub_div]
  rfl

theorem β_eq : p.β = p.s*p.b/(2*p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold β b X
  field_simp

theorem V_eq : p.V = p.s*p.v/(2*p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  rw [V,hp.β_eq]
  unfold α X v
  field_simp

theorem η_eq (ha : a ∈ Icc (2:ℝ) 3) :
    p.η a = p.E a/(p.u*p.U*p.l a) := by
  have := hp.u0
  have := hp.U0
  have := hp.norm_pos
  have := (hp.prices ha).2
  rw [η,hp.V_eq]
  unfold rr ll E
  field_simp

theorem heat_eq (g : ℝ) : p.heat g = p.H g/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  rw [heat,hp.slope_eq,hp.β_eq]
  unfold α' H c
  field_simp
  ring

end Good
end Tray

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
