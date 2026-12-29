module
public import Sharp.SplitHeat29FlameInfo
public import Sharp.SplitHeat29FlameHeat
public import Sharp.SplitHeat29FlameDeriv
public import Sharp.Turn29CenterTransfer
public import Sharp.Lift29HotSigned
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
open Rectangle Turn.Center.Cooling
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem multiplier : (order d-1)*(8/order d+4*δ/(d:ℝ)) =
    (1-p.j)*(8+4*p.y*p.w) := by
  have := v.good.hj.1
  have hn : 0 < p.j+1 := by positivity
  rw [v.q,v.width,v.d_eq]
  unfold Tray.D Tray.A Tray.n
  field_simp
  ring

theorem rent (hk : diffusivity μ k = δ) :
    Turn.Center.Cooling.rent d (diffusivity μ k) (L d (Band.high T δ) (wc T) T t)
      (Band.major d T δ t) (Orbit.clock.c t) t = p.rotateFee a (duration t) := by
  rw [Turn.Center.Cooling.rent,hk, v.common, v.prices.2,v.clock_C,v.unit]
  change p.c^2/2*(order d-1)*δ*(p.u^2*p.ll a+p.sup a*duration t*(8/order d+4*δ/(d:ℝ)))=_
  have hv : p.c^2*p.u^2 = 1 := by
    have := v.good.u0
    unfold Tray.c
    field_simp
  have h : (order d-1)*(8/order d+4*δ/(d:ℝ)) = (1-p.j)*(8+4*p.y*p.w) :=
    v.multiplier
  rw [v.order_eq,v.width] at h ⊢
  unfold Tray.rotateFee Tray.surcharge
  linear_combination (p.q-1)*p.D*p.ll a/2 * hv + p.c^2/2*p.D*p.sup a*duration t*h


theorem rotation_bound : p.rotateFee a (duration t) ≤ p.rotateFee a t := by
  have ht : duration t ≤ t := by
    have h := Real.add_one_le_exp (-2*t+ -2*t)
    rw [Real.exp_add,← sq] at h
    unfold duration
    linarith only [h]
  have hsup := v.good.sup_pos v.price
  have hj : 0 ≤ 1-p.j := by linarith only [v.good.hj.2]
  have hd := v.good.D0
  have hy := v.good.y0
  have hw := v.good.hw.1
  unfold Tray.rotateFee Tray.surcharge
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))

theorem expense (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : MinDiffusion μ δ) :
    Turn.Center.Cooling.cost (Band.profile T δ) (Band.scheme μ k T δ) μ k
      (L d (Band.high T δ) (wc T) T t) (Band.major d T δ t) t
      (chordInfo μ δ ((d:ℝ)/order d) t) ≤ p.expense g a t := by
  have hc : (Band.scheme μ k T δ).c t = Orbit.clock.c t := rfl
  have he : (Band.profile T δ).κ = 0 := rfl
  rw [Turn.Center.Cooling.cost,he,mul_zero,zero_mul,add_zero,hc,v.fixed,v.rent hk]
  exact add_le_add (v.bill_le hm hk)
    (add_le_add (add_le_add (v.fee_le hm hk hδ) le_rfl) v.rotation_bound)

end Feed

theorem running (hd : 4 ≤ d) (hm : Standard μ) (hk : diffusivity μ k = δ)
    (hδ : MinDiffusion μ δ) (hy : scale T ≤ 1/10)
    (hw : δ ∈ Icc 0 ((1+beta d)*scale T/8)) (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ∃ r, HasDerivAt (account d T δ) r t ∧
      Turn.Center.Cooling.cost (Band.profile T δ) (Band.scheme μ k T δ) μ k
        (L d (Band.high T δ) (wc T) T t) (Band.major d T δ t) t
        (chordInfo μ δ ((d:ℝ)/order d) t) ≤ r := by
  obtain ⟨p,g,a,v⟩ := feed hd ht hy hw
  exact ⟨p.price a,v.derivative,(v.expense hm hk hδ).trans v.comparison⟩

#print axioms running

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
