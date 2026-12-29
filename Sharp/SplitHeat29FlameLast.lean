module
public import Sharp.SplitHeat29FlameRun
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
namespace Tray
variable (p : Tray)

def varAt (g z : ℝ) := p.tempAt g z - p.u^2*z
def signal (g z : ℝ) := p.X*(2*p.n*(1-p.tempAt g z)+2*p.u^2*z)

def rEnd := p.U/(p.y^2*p.B0)
def lEnd := p.U/p.y^2
def span := 2-p.y
def KEnd (g : ℝ) := 2*p.n-p.y*(2*p.n*(1+2*p.j)/3+p.y*g)
def topR (g : ℝ) := p.span-p.y*p.KEnd g
def topH (g : ℝ) := p.KEnd g+p.A*p.topR g
def topY := 2*p.U^2-p.y
def topA (g : ℝ) := 2*p.U^2*p.A+2*p.n*(1-p.D)*p.topR g-p.B0
def topC (g : ℝ) :=
  (1-p.D)*p.topY*(4*(p.U^2-p.n*p.y*p.topR g)*p.span-p.topY*p.topR g)

def Vt := p.y*p.span
def Wt (g : ℝ) := (1-p.D)*p.y*p.topR g
def Yt := p.y*p.topY/(2*p.U)
def zt (g : ℝ) :=
  p.y*(1-p.D)*(p.U^2-p.n*p.y*p.topR g)/p.U
def tilt := p.Yt/p.Vt
def gainH (g : ℝ) := p.rEnd*(p.signal g p.zh-p.α)^2/p.varAt g p.zh
def gainC (g : ℝ) := p.lEnd*(2*p.tilt*p.zt g-p.tilt^2*p.Wt g)

def share (g a z : ℝ) := 2*p.tilt*(p.signal g z-a)-p.tilt^2*p.varAt g z

def low := 1+p.y/2+p.y^2/3

def lim := p.y/4+2*p.w/5

def enhanced (g z : ℝ) := p.topA g+p.A*p.U^2*z

def surchargeEnd (z : ℝ) := p.y*p.U^3*p.A*(2+z*(1-4*p.y))/2

def ledger (g z : ℝ) :=
  p.enhanced g z^2/(4*p.U*p.B0*p.topH g) -
  p.U*p.A*(2+z*(1-4*p.y))/(4*p.B0)

theorem end_poly (hp : p.Good) {g : ℝ} (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ 2*p.span^2*p.topH g*(4*p.y*p.B0*p.U^2-
        p.surchargeEnd p.low-2*p.y*p.B0*p.U^2*p.lim-Digits.Vector.CoreFlame.mean p.y p.j p.w)+
      p.U*(p.y*p.span^2*(p.enhanced g p.low)^2+p.B0*p.topH g*p.topC g) :=
  cert_last hg (Ioc_subset_Icc_self hp.hy) (Ioc_subset_Icc_self hp.hj) hp.hw

namespace Good
variable {p : Tray} (hp : p.Good)
include hp

theorem span0 : 0 < p.span := by unfold span;linarith only [hp.hy.2]

theorem Vt0 : 0 < p.Vt := mul_pos hp.y0 hp.span0

theorem end_pos {g : ℝ} (hs : p.s = p.y) (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 < p.topH g := by
  have hK : p.K g = p.KEnd g := by unfold K KEnd; rw [hs]
  have hZ : p.Z g = p.y*p.topR g := by unfold Z topR width span;rw [hK,hs]
  have h := (hp.Zbound hg).1
  rw [hZ] at h
  have hh : 0 < p.topR g := pos_of_mul_pos_right h hp.y0.le
  have hk : 0 < p.KEnd g := by linarith only [hK,(hp.Kbound hg).1]
  exact add_pos_of_pos_of_nonneg hk (mul_nonneg hp.A0 hh.le)
end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
