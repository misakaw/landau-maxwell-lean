module
public import Sharp.SplitHeat29FlameScheme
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
variable {i k : Fin d}

def Tray.tempAt (p : Tray) (g z : ℝ) := 1+(z-1)*p.R g
def Tray.diffAt (p : Tray) (g z : ℝ) := 1+(p.j-p.j*z)*p.R g

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem order_eq : order d = p.q := v.q
theorem j_eq : 1/order d = p.j := v.rank
theorem D_eq (hk : diffusivity μ k = δ) : diffusivity μ k = p.D := hk.trans v.width

theorem x0 : 0 < p.X := v.clock_X ▸ (Orbit.clock_valid T).positive _ v.time

theorem side (μ : Measure (Space d)) (i : Fin d) :
    clockTemp μ t i = p.tempAt g (Velocity.diagonal μ i) := by
  rw [clockTemp,v.temp,Tray.tempAt,mul_comm]

theorem hot (hk : diffusivity μ k = δ) : clockTemp μ t k = 1+p.q*p.m g := by
  rw [v.side,Tangent.axis_val v.two,v.D_eq hk,v.order_eq]
  unfold Tray.tempAt Tray.m
  ring

theorem pres (μ : Measure (Space d)) (i : Fin d) :
    prescribed μ t i = p.diffAt g (Velocity.diagonal μ i) := by
  rw [Tangent.cold_M v.two,v.temp,v.rank,BeamModel.M,v.temp,
    show p.R g/order d = beta d*p.R g by unfold beta;ring,v.rank]
  unfold Tray.diffAt
  ring

theorem low (hk : diffusivity μ k = δ) : prescribed μ t k = p.h g := by
  rw [prescribed,v.temp,v.D_eq hk]
  unfold Tray.h Tray.m
  ring

theorem axial : (Band.profile T δ).axial t = p.α := by
  change (scale t)^2*(2*scale T-scale t)+δ*Orbit.clock.u t=_
  rw [v.current,v.last,v.width,v.clock_X]
  rfl

theorem trans : (Band.profile T δ).H t = p.β := by
  change scale t*(scale T/(1-scale T)-Orbit.clock.u t)=_
  rw [v.current,v.last,v.clock_X]
  rfl

theorem diff : (Band.profile T δ).diff t = p.V := by
  rw [Profile.diff,v.axial,v.trans]
  rfl

theorem speed : (Band.profile T δ).speed t = p.α' := by
  change 2*(1-scale t)*scale t*(4*scale T-3*scale t)+δ*Orbit.clock.c t=_
  rw [v.current,v.last,v.width,v.clock_C]
  unfold Tray.α' Tray.u
  ring

theorem transverse : (Band.profile T δ).D t + 2*(Band.profile T δ).H t =
    2*p.y/p.U-4*p.X := by
  change 2*scale T/(1-scale T)-4*Orbit.clock.u t-2*(Band.profile T δ).H t+
    2*(Band.profile T δ).H t=_
  rw [sub_add_cancel,v.last,v.clock_X]
  rfl
end Feed

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
