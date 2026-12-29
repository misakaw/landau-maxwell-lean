module
public import Sharp.SplitHeat29FlameValue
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

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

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
    (Band.profile T δ).charge (Band.scheme μ k T δ) k t = p.fixedFee a := by
  rw [charge_pair (v.forcing μ k),v.axial,v.trans,v.order_eq]
  rfl

end Feed

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
