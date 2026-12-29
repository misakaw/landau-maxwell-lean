module
public import Sharp.SplitHeat29FlameArea
public import Sharp.SplitHeat29FlamePhysical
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
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}

def reserve (d : ℕ) (T δ t : ℝ) :=
  area (scale t/scale T) (scale T) (beta d) (Band.width d T δ) /
    (2*scale T*Band.ratio T δ*(1-scale T)^2)

def account (d : ℕ) (T δ t : ℝ) :=
  Band.principal d T δ t+order d*Band.H0 (scale T) t+reserve d T δ t

theorem initial (d : ℕ) (T δ : ℝ) : account d T δ 0 = 0 := by
  have hc : Orbit.clock.c 0 = 1 := by
    change Real.exp (2*0)=1
    simp
  simp [account,Band.principal,reserve,Band.H0,hc,scale,origin]

theorem smooth (d : ℕ) (T δ : ℝ) : Continuous (account d T δ) := by
  have hi := (fun t => Band.H0_deriv (scale T) t)
  have h : Continuous (Band.H0 (scale T)) := continuous_iff_continuousAt.mpr
    (fun x => (hi x).continuousAt)
  have hA : Continuous (fun x => area x (scale T) (beta d) (Band.width d T δ)) :=
    continuous_iff_continuousAt.mpr (fun x => (area_deriv _ _ _ _).continuousAt)
  have hs : Continuous scale :=
    continuous_iff_continuousAt.mpr (fun x => (Chord.scale_ode x).continuousAt)
  unfold account Band.principal reserve R L BeamModel.weight
  apply Continuous.add
  · fun_prop
  exact (hA.comp (hs.div_const (scale T))).div_const _

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem coord : scale t/scale T = p.x := by
  rw [v.current,v.last,Tray.s,mul_div_cancel_right₀ _ v.good.y0.ne']

theorem index : Band.width d T δ = p.w := by
  have := v.good.n0
  have := v.good.y0
  rw [Band.width,v.width,v.rank,v.last,Tray.D,Tray.A]
  change p.y*(p.n*p.w)/(p.n*p.y)=p.w
  field_simp

theorem mass : (d:ℝ)-order d*δ = p.zh := by
  have := v.good.hj.1
  rw [v.d_eq,v.q,v.width]
  unfold Tray.zh Tray.q Tray.n
  field_simp
  ring

theorem trace : order d*δ = p.zc := by
  rw [v.q,v.width]
  rfl

theorem base_eq : Band.base (scale T) t = p.baseRate := by
  rw [Band.base,v.last,v.clock_c,v.current]
  have := v.good.U0
  have := v.good.u0
  change 2/p.U^2+2/p.U-4*(1/p.u)/p.U+3*(1/p.u)^2/2-5/2+2*p.u^2=_
  unfold Tray.baseRate Tray.lead Tray.c Tray.β Tray.X
  field_simp
  unfold Tray.u Tray.U
  ring
end Feed

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
