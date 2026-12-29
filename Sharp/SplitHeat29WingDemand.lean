module
public import Sharp.SplitHeat29WingValue
public import Sharp.SplitHeat29LineCharges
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
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def request (μ : Measure (Space d)) (k : Fin d) (T δ t : ℝ) (i : Fin d) :=
  Orbit.clock.c t*prescribed μ t i+Orbit.clock.u t*
    (profile d T δ).N (scheme μ k T δ) k t i

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem request_eq (μ : Measure (Space d)) (k i : Fin d) :
    request μ k T δ t i =
      p.c + p.slope*(prescribed μ t i-1)+(profile d T δ).demand k t i+
        flux k (Dual.axis k (p.rr a) (p.ll a)) p.V i := by
  have hN : (scheme μ k T δ).N t = Velocity.driftRate (prescribed μ t) (order d) := rfl
  rw [request,Profile.N,hN,v.pricing,adjusted,Tangent.drift_point v.two,v.n_eq,v.diff]
  change Orbit.clock.c t*prescribed μ t i+Orbit.clock.u t*
    (4*p.n*(1-prescribed μ t i) +
      ((profile d T δ).demand k t i+
        flux k (Dual.axis k (p.rr a) (p.ll a)) p.V i)/Orbit.clock.u t) = _
  rw [v.clock_C,v.clock_X]
  have he : 4*p.X*p.n = 2*p.c*p.n*p.s := by unfold Tray.X Tray.c;ring
  rw [mul_add p.X,mul_div_cancel₀ _ v.x0.ne']
  unfold Tray.slope
  linear_combination (1-prescribed μ t i)*he

theorem hot_request (hk : diffusivity μ k = δ) :
    request μ k T δ t k = p.heat g := by
  rw [v.request_eq,v.low hk]
  simp only [Profile.demand,SplitHeat.two,ite_true,flux,v.speed,v.trans]
  unfold Tray.heat Tray.h
  ring

theorem cold_request (μ : Measure (Space d)) (hi : i ≠ k) :
    request μ k T δ t i =
      p.lead+p.slope*((p.j-p.j*Velocity.diagonal μ i)*p.R g)+p.j*p.η a := by
  rw [v.request_eq,v.pres]
  simp only [Profile.demand,SplitHeat.two,ite_eq_right hi,flux,Dual.axis,ite_true,
    v.j_eq]
  rw [v.transverse,v.trans,v.axial]
  have he : p.c+2*p.y/p.U-4*p.X=p.lead := by
    have := v.good.u0
    have := v.good.U0
    unfold Tray.lead Tray.c Tray.X
    field_simp
    unfold Tray.u Tray.U
    ring
  unfold Tray.diffAt Tray.η Tray.V
  rw [← he]
  ring
end Feed
#print axioms Feed.cold_request

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem flow (hm : Standard μ) (i : Fin d) :
    changeRate (prescribed μ t) (clockTemp μ t) i = 2*p.n*(1-clockTemp μ t i) := by
  rw [change_rate v.two hm,clockVarHalf,v.rel]
  unfold meanSq
  ring

theorem drift (hm : Standard μ) (hk : diffusivity μ k = δ) :
    driftBill (prescribed μ t) (Dual.axis k (p.hotQ a) (p.coldQ a)) (clockTemp μ t) =
      p.drift g a := by
  rw [driftBill_alt]
  change (∑ i, Dual.axis k (p.hotQ a) (p.coldQ a) i*
    changeRate (prescribed μ t) (clockTemp μ t) i) = _
  let F := fun z => p.coldQ a*(2*p.n*(1-p.tempAt g z))
  rw [Tray.drift,mul_assoc p.q,← v.order_eq]
  refine Tangent.combine_affine v.two hm k F ?_ ?_ ?_ ?_
  · rw [Dual.axis,ite_eq_left rfl,v.flow hm,v.hot hk,v.order_eq]
    ring
  · intro i hi
    rw [Dual.axis,ite_eq_right hi,v.flow hm,v.side]
  · intro z
    unfold F Tray.tempAt
    ring
  rw [v.D_eq hk]
  unfold F Tray.tempAt Tray.m
  ring

theorem angular (hm : Standard μ) (hk : diffusivity μ k = δ) :
    (∑ i, (1/order d)*p.c^2/2 * rowSq (star k)
      (Dual.axis k (p.rr a) (p.ll a)) i * clockTemp μ t i) = p.angularBill g a := by
  let F := fun z => p.j*p.c^2/2*p.rr a*p.tempAt g z
  let H := p.j*p.c^2/2*(p.q*p.ll a)*(1+p.q*p.m g)
  have he : (∑ i, (1/order d)*p.c^2/2 * rowSq (star k)
      (Dual.axis k (p.rr a) (p.ll a)) i * clockTemp μ t i) = H + order d*F (diffusivity μ k) := by
    refine Tangent.combine_affine v.two hm k F (f:=fun i =>
      (1/order d)*p.c^2/2 * rowSq (star k)
        (Dual.axis k (p.rr a) (p.ll a)) i * clockTemp μ t i) ?_ ?_ ?_ rfl
    · rw [square_row,Dual.axis,ite_eq_left rfl,v.hot hk,v.j_eq,v.order_eq]
    · intro i hi
      rw [square_row,Dual.axis,ite_eq_right hi,v.side,v.j_eq]
    intro z
    unfold F Tray.tempAt
    ring
  rw [he,v.order_eq,v.D_eq hk]
  have := v.good.hj.1
  unfold H F Tray.angularBill Tray.tempAt Tray.m Tray.q
  field_simp
  ring

theorem fixed (μ : Measure (Space d)) (k : Fin d) :
    (profile d T δ).charge (scheme μ k T δ) k t = p.fixedFee a := by
  rw [charge_pair (v.forcing μ k),v.axial,v.trans,v.order_eq]
  rfl

end Feed

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
