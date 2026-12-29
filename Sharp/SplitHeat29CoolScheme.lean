module
public import Sharp.SplitHeat29CoolScaled
public import Sharp.SplitHeat29TangentRequest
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
section
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def profile (d : ℕ) (T δ : ℝ) : Profile where
  H := (shift T).H
  D := (shift T).D
  κ := 0
  axial t := (scale t)^2*ratio d T δ/(2*(1-scale T))+
    scale t*(scale T-scale t)*(4*δ+scale t*(6*scale T+beta d-7*δ))
  speed t := 2*(1-scale t)*(scale t*ratio d T δ/(1-scale T)+
    (scale T-2*scale t)*(4*δ)+scale t*(2*scale T-3*scale t)*(6*scale T+beta d-7*δ))

def weightsAt (k : Fin d) (T δ : ℝ) := Dual.axis k (high d T δ) (wc T)
def scheme (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :=
  Orbit.clock.scheme μ k (weightsAt k T δ) T

theorem valid (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :
    (profile d T δ).Valid (scheme μ k T δ) T := by
  refine ⟨⟨by simp [profile,shift,scale],fun t _ => shift_diag T t,
    (Orbit.clock_valid T).positive⟩,by simp [profile,scale],?_⟩
  intro t _
  have h := Chord.scale_ode t
  apply ((((h.pow 2).mul_const (ratio d T δ)).div_const (2*(1-scale T))).add
    ((h.mul (h.const_sub (scale T))).mul
      ((h.mul_const (6*scale T+beta d-7*δ)).const_add (4*δ)))).congr_deriv
  simp only [profile]
  simp only [Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]
  ring

theorem positive_weight (ht : 0 < T) (hδ : 0 ≤ δ) (k i : Fin d) :
    0 < weightsAt k T δ i := by
  have := positive ht
  have := remaining T
  have hb : 0 ≤ beta d := by
    have he : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
    exact one_div_nonneg.mpr (sub_nonneg.mpr he)
  unfold weightsAt Dual.axis high wc ratio
  split <;> positivity

theorem match_weight (ht : 0 < T) (k i : Fin d) (δ : ℝ) :
    1/weightsAt k T δ i = 2*(profile d T δ).shift k T i := by
  have h := remaining T
  have hy := positive ht
  by_cases hi : i=k
  · simp only [weightsAt,Dual.axis,hi,ite_true,profile,Profile.shift,two,high,one_div,inv_div]
    rw [sub_self,mul_zero,zero_mul,add_zero]
    field_simp
  simp only [weightsAt,Dual.axis,ite_eq_right hi,Profile.shift,profile,two]
  exact (matches_eq T).2

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem clock_X : Orbit.clock.u t = p.X := v.clock_u
theorem clock_C : Orbit.clock.c t = p.c := v.clock_c

theorem pricing (μ : Measure (Space d)) (k : Fin d) :
    (scheme μ k T δ).p t = Dual.axis k (p.rr a) (p.ll a) := by
  change evolve (Dual.axis k (high d T δ) (wc T)) T t = _
  rw [BeamModel.weights,v.prices.1,v.prices.2]
  rfl

theorem n_eq : Axial.n (order d) = p.n := by
  unfold Axial.n
  rw [v.q,one_div_one_div]
  rfl

theorem forcing (μ : Measure (Space d)) (k : Fin d) :
    (scheme μ k T δ).q t = Dual.axis k (p.hotQ a) (p.coldQ a) := by
  rw [Scheme.q,v.pricing]
  change force (star k) _ (Orbit.clock.c t) = _
  rw [source_pair v.two,show 1/order d = p.j from v.rank,v.clock_C]
  rfl

end Feed
end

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

theorem axial : (profile d T δ).axial t = p.α := by
  simp only [profile,ratio,v.current,v.last,v.width,v.rank]
  rfl

theorem trans : (profile d T δ).H t = p.β := by
  change scale t*(scale T/(1-scale T)-Orbit.clock.u t)=_
  rw [v.current,v.last,v.clock_X]
  rfl

theorem diff : (profile d T δ).diff t = p.V := by
  rw [Profile.diff,v.axial,v.trans]
  rfl

theorem speed : (profile d T δ).speed t = p.α' := by
  simp only [profile,ratio,v.current,v.last,v.width,v.rank]
  rfl

theorem transverse : (profile d T δ).D t + 2*(profile d T δ).H t =
    2*p.y/p.U-4*p.X := by
  change 2*scale T/(1-scale T)-4*Orbit.clock.u t-2*(profile d T δ).H t+
    2*(profile d T δ).H t=_
  rw [sub_add_cancel,v.last,v.clock_X]
  rfl
end Feed

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
