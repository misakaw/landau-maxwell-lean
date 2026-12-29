module
public import Sharp.SplitHeat29BandValue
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

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

open Chord

theorem cold_info (hd : 4 ≤ d) (hm : Standard μ) (hk : diffusivity μ k = δ)
    (hδ : MinDiffusion μ δ) (ht : 0 < t) (hy : scale t ≤ 1/3) :
    (∑ i ∈ Finset.univ.erase k, chordInfo μ δ ((d:ℝ)/order d) t i) ≤
      order d / scale t := by
  have hd' : 2 ≤ d := by omega
  have hq := order_pos hd'
  have hs := positive ht
  have hl := bandClock_pos_of_pos hd' hδ.1 hδ.2.1 ht
  have he : upperWidth d t = scale t+driftWidth d t/order d := by
    rw [upperWidth,band_expansion,show (d:ℝ) = order d+1 by simp [order] ]
    unfold driftWidth
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ (upper_pos hd' ht)).mp
  rw [cold_sum_eq hd' hm hδ hk ht,he]
  have h : bandClock d δ t = scale t-(1-δ)*driftWidth d t := by
    rw [band_expansion]
    unfold driftWidth
    ring
  have hw := mul_le_mul_of_nonneg_left (main_width hd ht hy) (sub_nonneg.mpr hδ.2.1)
  have hm' : (driftWidth d t-angularWidth d t+angularWidth d t*δ)/bandClock d δ t ≤
      driftWidth d t/scale t := by
    rw [div_le_div_iff₀ hl hs,h]
    linarith only [hw]
  refine (add_le_add le_rfl hm').trans (le_of_eq ?_)
  field_simp

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem fee_le (hm : Standard μ) (hk : diffusivity μ k = δ)
    (hδ : MinDiffusion μ δ) :
    fee k ((scheme μ k T δ).p t) (Orbit.clock.c t) ((profile T δ).diff t)
      (chordInfo μ δ ((d:ℝ)/order d) t) ≤ p.flowFee a := by
  have he := cold_info v.dim hm hk hδ v.time.1 (by rw [v.current]; exact v.good.s3)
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

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
