module
public import Sharp.SplitHeat29CoolFeed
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
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}

def ratio (d : ℕ) (T δ : ℝ) := (5+12*scale T+6*beta d+25*δ)/20
def high (d : ℕ) (T δ : ℝ) := (1-scale T)/((scale T)^2*ratio d T δ)
def major (d : ℕ) (T δ t : ℝ) := R d (high d T δ) (wc T) T t

def Tray.norm (p : Tray) := p.U^2/(p.u^3*p.y^2*p.B0)

namespace Tray.Good
variable (hp : p.Good)
include hp

theorem norm_pos : 0 < p.norm :=
  div_pos (pow_pos hp.U0 _)
    (mul_pos (mul_pos (pow_pos hp.u0 _) (pow_pos hp.y0 _)) hp.B0pos)

theorem adjoint (a : ℝ) :
    let w := p.U/(p.y^2*p.B0)
    let z := p.U/p.y^2
    let m := (w+1/p.j*z)/(1+1/p.j)
    let F := p.U/p.u*(1-p.n*p.J a/p.u^2)
    m*(p.U/p.u)+(w-m)*F = p.norm*p.r a ∧
      m*(p.U/p.u)+(z-m)*F = p.norm*p.l a := by
  have hu := hp.u0
  have hy := hp.y0
  have hj := hp.hj.1
  have hb := hp.B0pos
  have hn : 0 < p.j+1 := by positivity
  dsimp only
  unfold norm r l e n
  constructor <;> field_simp <;> ring

end Tray.Good
namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem price_base : ratio d T δ = p.B0 := by
  rw [ratio,v.last,v.rank,v.width]
  rfl

theorem last_high : high d T δ = p.U/(p.y^2*p.B0) := by
  rw [high,v.price_base,v.last]
  rfl

theorem last_low : wc T = p.U/p.y^2 := by
  rw [wc,v.last]
  rfl

theorem prices :
    R d (high d T δ) (wc T) T t = p.norm*p.r a ∧
    L d (high d T δ) (wc T) T t = p.norm*p.l a := by
  unfold R L BeamModel.weight
  rw [v.q,v.d_eq,v.slow,v.rapid,v.last_high,v.last_low]
  exact v.good.adjoint a

theorem common : major d T δ t = p.norm*p.P a := by
  exact v.prices.1

theorem majorizes :
    R d (high d T δ) (wc T) T t ≤ major d T δ t ∧
    L d (high d T δ) (wc T) T t ≤ major d T δ t := by
  rw [v.prices.1,v.prices.2,v.common]
  exact ⟨mul_le_mul_of_nonneg_left (v.good.top v.price).1 v.good.norm_pos.le,
    mul_le_mul_of_nonneg_left (v.good.top v.price).2 v.good.norm_pos.le⟩

end Feed
#print axioms Feed.prices
#print axioms Feed.majorizes

namespace Tray
variable (p : Tray)

def q := 1/p.j
def c := 1/p.u
def X := p.s/(2*p.u)
def zz (g : ℝ) := p.Z g/p.u^2
def α := p.s^2*p.B0/(2*p.U)+p.s*(p.y-p.s)*(p.C0+p.s*p.C1)
def β := p.s*(p.y/p.U-p.X)
def α' := 2*p.u*(p.s*p.B0/p.U+(p.y-2*p.s)*p.C0+p.s*(2*p.y-3*p.s)*p.C1)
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
  p.c^2/2*(1-p.j)*p.D*p.sup a*t*(8+4*p.D/p.n)

def raw (g a t : ℝ) :=
  p.rr a*(p.heat g)^2/(2*p.h g) + p.ll a/2*(p.meanCost g a+p.rest g a) +
    p.rr a*p.hotRate g+p.ll a*p.coldRate g+p.extra a*p.baseRate+p.surcharge a t

def cap := p.s*(2-p.s)/4
def book := p.u*charge p.x p.y p.j p.w/(p.y^2*p.B0*p.U^2)

def zh := p.q*(p.n-p.D)
def zc := p.q*p.D
def meanRate (a : ℝ) :=
  p.s^2*((4*p.rr a-2*p.ll a)*p.zh + (2*p.n*p.ll a-2*p.j*p.rr a)*p.zc)
    + 4*p.s*p.u*(p.rr a*p.zh+p.ll a*p.zc)

def price (a : ℝ) := p.meanRate a+p.q*p.anchor*p.baseRate+p.book

end Tray

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
