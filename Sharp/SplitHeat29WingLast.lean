module
public import Sharp.SplitHeat29WingRun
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

theorem end_poly (hp : p.Good) {g : ℝ} (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ 2*p.span^2*p.topH g*(4*p.y*p.B0*p.U^2-Digits.Vector.CoreWing.mean p.y p.j p.w)+
      p.U*(p.y*p.span^2*(p.topA g)^2+p.B0*p.topH g*p.topC g) :=
  cert_last hg (Ioc_subset_Icc_self hp.hy) (Ioc_subset_Icc_self hp.hj) hp.hw hp.away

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

namespace Tray

theorem R_end {p : Tray} (hs : p.s=p.y) (g : ℝ) : p.R g = p.U^2-p.j*(p.y*p.topR g) := by
  unfold R u Z width topR span K KEnd U
  rw [hs]

theorem u_end {p : Tray} (hs : p.s=p.y) : p.u = p.U := by unfold u U;rw [hs]

variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem hot_var (hs : p.s=p.y) (g : ℝ) :
    p.varAt g p.zh = p.y^2*p.topH g := by
  rw [varAt,tempAt,R_end hs,u_end hs]
  have := hp.hj.1
  unfold zh q n D topH topR span U
  field_simp
  ring

omit hp in
theorem cold_var (hs : p.s=p.y) (g : ℝ) :
    p.varAt g p.D = p.Vt+p.j*p.Wt g := by
  rw [varAt,tempAt,R_end hs,u_end hs]
  unfold Vt Wt span U
  ring

theorem hot_sig (hs : p.s=p.y) (g : ℝ) :
    p.signal g p.zh - p.α = p.y^2*p.topA g/(2*p.U) := by
  rw [signal,tempAt,R_end hs,α,X,u_end hs,hs]
  have := hp.U0
  have := hp.hj.1
  unfold zh q topA B0 D n
  field_simp
  unfold U
  ring

theorem cold_sig (hs : p.s=p.y) (g : ℝ) :
    p.signal g p.D-p.β = p.Yt+p.j*p.zt g := by
  rw [signal,tempAt,R_end hs,β,X,u_end hs,hs]
  have := hp.U0
  unfold Yt zt topY n
  field_simp
  unfold U
  ring

theorem project_mean (hs : p.s=p.y) (g : ℝ) :
    p.q*p.lEnd*p.share g p.β p.D =
      p.q*p.lEnd*p.Yt^2/p.Vt+p.gainC g := by
  have := hp.hj.1
  have := hp.Vt0
  rw [share,hp.cold_sig hs,cold_var hs]
  unfold gainC tilt q
  field_simp
  ring

end Good
end Tray

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
