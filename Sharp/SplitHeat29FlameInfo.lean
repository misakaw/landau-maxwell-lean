module
public import Sharp.SplitHeat29FlameValue
public import Sharp.SplitHeat29RectangleInformation
public import Sharp.ChordSplit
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

open Chord

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem fee_le (hm : Standard μ) (hk : diffusivity μ k = δ)
    (hδ : MinDiffusion μ δ) :
    fee k ((Band.scheme μ k T δ).p t) (Orbit.clock.c t) ((Band.profile T δ).diff t)
      (chordInfo μ δ ((d:ℝ)/order d) t) ≤ p.flowFee a := by
  have he := Band.cold_info v.dim hm hk hδ v.time.1 (by rw [v.current]; exact v.good.s3)
  rw [v.current] at he
  have hq := order_pos v.two
  have hr := v.good.rr_pos v.price
  rw [v.pricing,v.diff,v.clock_C,fee]
  simp only [Dual.axis,ite_true,← Finset.mul_sum,Finset.sum_add_distrib,Tangent.side_const]
  have hx := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*p.V^2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hx) hr.le) (by positivity)).trans (le_of_eq ?_)
  have := v.good.s0
  unfold Tray.flowFee
  field_simp

end Feed
#print axioms Feed.fee_le

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
