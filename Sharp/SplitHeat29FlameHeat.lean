module
public import Sharp.SplitHeat29FlameDemand
public import Sharp.SplitHeat29FlameLinear
public import Sharp.SplitHeat29FlameVertex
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

theorem transverse_sum (hm : Standard μ) (hk : diffusivity μ k = δ) :
    (∑ i ∈ Finset.univ.erase k, p.j*Velocity.diagonal μ i) = p.D := by
  rw [← Finset.mul_sum,Tangent.side_sum v.two hm,v.D_eq hk,v.q]
  have := v.good.hj.1
  field_simp

theorem vertex_sum (hm : Standard μ) (hk : diffusivity μ k = δ) :
    (∑ i ∈ Finset.univ.erase k, p.localHeat g a (p.j*Velocity.diagonal μ i)) ≤
      p.q*p.lead^2+p.meanCost g a+p.rest g a := by
  rw [← v.good.remainder v.heat a,← v.order_eq]
  exact Band.vertex k (fun i => mul_nonneg v.good.hj.1.le (hm.diag_nonneg i))
    (v.transverse_sum hm hk) (v.good.chord v.heat a)

theorem thermal (hm : Standard μ) (hk : diffusivity μ k = δ) :
    (∑ i, Dual.axis k (p.rr a) (p.ll a) i * (request μ k T δ t i)^2 /
      (2*prescribed μ t i)) ≤ p.heatBill g a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),v.hot_request hk,v.low hk,
    Tray.heatBill,show Dual.axis k (p.rr a) (p.ll a) k=p.rr a by simp [Dual.axis] ]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (v.vertex_sum hm hk) (by
      exact div_nonneg (v.good.ll_pos v.price).le (by norm_num))))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hii := (Finset.mem_erase.mp hi).1
  rw [Dual.axis,ite_eq_right hii,v.cold_request μ hii,v.pres]
  unfold Tray.localHeat Tray.diffAt
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem bill_le (hm : Standard μ) (hk : diffusivity μ k = δ) :
    (Band.profile T δ).billAt (Band.scheme μ k T δ) k t (clockTemp μ t) ≤
      p.heatBill g a+p.angularBill g a+2*p.X*p.drift g a := by
  have hq : force (Band.scheme μ k T δ).L ((Band.scheme μ k T δ).p t)
      ((Band.scheme μ k T δ).c t) = Dual.axis k (p.hotQ a) (p.coldQ a) := v.forcing μ k
  rw [Profile.billAt,bill,hq,v.pricing]
  change cost (star k) (prescribed μ t) ((Band.profile T δ).N (Band.scheme μ k T δ) k t)
    (Dual.axis k (p.rr a) (p.ll a)) (Orbit.clock.c t) (Orbit.clock.u t) (clockTemp μ t) +
    2*Orbit.clock.u t*driftBill (prescribed μ t) (Dual.axis k (p.hotQ a) (p.coldQ a))
      (clockTemp μ t) ≤ _
  rw [v.drift hm hk, v.clock_X, cost, Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · rw [← v.clock_X]
    exact v.thermal hm hk
  · rw [v.clock_C,v.angular hm hk]

end Feed
#print axioms Feed.thermal
#print axioms Feed.bill_le

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
