module
public import Sharp.SplitHeat29CoolAccount
public import Sharp.SplitHeat29CoolScheme
public import Sharp.Pack29CoolCert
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
namespace Tray
variable (p : Tray)

def varAt (g z : ℝ) := p.tempAt g z - p.u^2*z
def signal (g z : ℝ) := p.X*(2*p.n*(1-p.tempAt g z)+2*p.u^2*z)

def rEnd := p.U/(p.y^2*p.B0)
def lEnd := p.U/p.y^2
def span := 2-p.y
def KEnd (g : ℝ) := 2*p.n-p.y*(2*p.n*(1+2*p.j)/3+p.y*(g-p.j*p.j/2+p.y/16))
def topR (g : ℝ) := p.span-p.y*p.KEnd g
def topH (g : ℝ) := p.y*p.KEnd g+p.D*p.topR g
def topY := 2*p.U^2-p.y
def topA (g : ℝ) := 2*p.U^2*p.D+2*p.y*p.n*(1-p.D)*p.topR g-p.y*p.B0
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

theorem end_poly (hp : p.Good) {g : ℝ} (hg : g ∈ Icc (1/6:ℝ) (13/60)) :
    0 ≤ 2*p.span^2*p.topH g*(39*p.y*p.B0*p.U^2/10-Digits.Vector.CoreCool.mean p.y p.j p.w)+
      p.U*(p.span^2*(p.topA g)^2+p.B0*p.topH g*p.topC g) :=
  cert_last hg hp.hy (Ioc_subset_Icc_self hp.hj) hp.hw

namespace Good
variable {p : Tray} (hp : p.Good)
include hp

theorem span0 : 0 < p.span := by unfold span;linarith only [hp.hy.2]

theorem Vt0 : 0 < p.Vt := mul_pos hp.y0 hp.span0

theorem end_pos {g : ℝ} (hs : p.s = p.y) (hg : g ∈ Icc (1/6:ℝ) (13/60)) :
    0 < p.topH g := by
  have hK : p.K g = p.KEnd g := by unfold K KEnd; rw [hs]
  have hZ : p.Z g = p.y*p.topR g := by unfold Z topR width span;rw [hK,hs]
  have h := (hp.Zbound hg).1
  rw [hZ] at h
  have hh : 0 < p.topR g := pos_of_mul_pos_right h hp.y0.le
  have hk : 0 < p.KEnd g := by linarith only [hK,(hp.Kbound hg).1]
  exact add_pos_of_pos_of_nonneg (mul_pos hp.y0 hk) (mul_nonneg hp.D0 hh.le)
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
    p.varAt g p.zh = p.y*p.topH g := by
  rw [varAt,tempAt,R_end hs,u_end hs]
  have := hp.hj.1
  unfold zh q n topH topR span U
  field_simp
  ring

omit hp in
theorem cold_var (hs : p.s=p.y) (g : ℝ) :
    p.varAt g p.D = p.Vt+p.j*p.Wt g := by
  rw [varAt,tempAt,R_end hs,u_end hs]
  unfold Vt Wt span U
  ring

theorem hot_sig (hs : p.s=p.y) (g : ℝ) :
    p.signal g p.zh - p.α = p.y*p.topA g/(2*p.U) := by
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

open Band (H0)
namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem high_gain (hs : p.s=p.y) (hg : g ∈ Icc (1/6:ℝ) (13/60)) :
    p.gainH g = p.topA g^2/(4*p.U*p.y*p.B0*p.topH g) := by
  have := hp.y0
  have := hp.U0
  have := hp.B0pos
  have := hp.end_pos hs hg
  rw [gainH,hp.hot_sig hs,hp.hot_var hs]
  unfold rEnd
  field_simp
  ring

theorem cold_gain (g : ℝ) :
    p.gainC g = p.topC g/(4*p.U*p.y*p.span^2) := by
  have := hp.y0
  have := hp.U0
  have := hp.span0
  unfold gainC lEnd tilt Yt Vt zt Wt topC
  field_simp
  ring

theorem terminal (hs : p.s=p.y) (hg : g ∈ Icc (1/6:ℝ) (13/60)) :
    Digits.Vector.CoreCool.mean p.y p.j p.w/(2*p.y*p.B0*p.U^2) ≤
      39/20+p.gainH g+p.gainC g := by
  have := hp.y0
  have := hp.U0
  have := hp.span0
  have := hp.B0pos
  have := hp.end_pos hs hg
  rw [hp.high_gain hs hg,hp.cold_gain]
  field_simp
  linarith only [p.end_poly hp hg]

end Good
end Tray

open Rectangle
variable {p : Tray} {t T δ a g : ℝ}

namespace Feed
variable (v : Feed d δ T T p g a)
include v

theorem full : p.s = p.y := v.current.symm.trans v.last

theorem last_reserve : reserve d T δ T ≤ 39/20+p.gainH g+p.gainC g := by
  have hs := positive v.time.1
  rw [reserve,div_self hs.ne',total,v.price_base,v.width,v.rank,v.last]
  exact v.good.terminal v.full v.heat

theorem origin_cancel : H0 (scale T) T = 1+p.lEnd*p.Yt^2/p.Vt := by
  have := v.good.y0
  have := v.good.U0
  have := v.good.span0
  rw [H0,v.clock_c,Tray.u_end v.full,v.last]
  change p.U^2/(2*p.y^2)*((2/p.U^2+2/p.U-5/2)*(1/p.U-1)-(2/p.U)*((1/p.U)^2-1)+
    ((1/p.U)^3-1)/2+2*p.y) = _
  unfold Tray.lEnd Tray.Yt Tray.Vt Tray.topY
  field_simp
  unfold Tray.U Tray.span
  ring
end Feed
#print axioms Feed.last_reserve
#print axioms Feed.origin_cancel

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
