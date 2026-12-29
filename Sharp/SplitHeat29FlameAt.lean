module
public import Sharp.SplitHeat29FlameLast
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

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
