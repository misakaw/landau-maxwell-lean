module
public import Sharp.SplitHeat29FlameParts
public import Sharp.SplitHeat29FlameSweep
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
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem charge_cap (hg : g ∈ Icc (1/10:ℝ) (1/4)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.raw g a p.cap = p.norm * p.total g a / (2*p.u^2*p.U^2) := by
  rw [raw,mul_add (p.ll a / 2),hp.mean_eq g ha,hp.rest_eq hg ha,hp.hot_eq,hp.cold_eq,
    hp.base_eq,hp.tax_eq,hp.heat_eq]
  unfold rr ll extra total small
  ring

theorem raw_bound (hg : g ∈ Icc (1/10:ℝ) (1/4)) (ha : a ∈ Icc (2:ℝ) 3)
    {t : ℝ} (ht : t ≤ p.cap) : p.raw g a t ≤ p.book := by
  have h := hp.enough hg ha
  apply le_trans (b:=p.raw g a p.cap)
  · unfold raw
    refine add_le_add le_rfl ?_
    have hsup := hp.sup_pos ha
    have hj : 0 ≤ 1-p.j := by linarith only [hp.hj.2]
    have hd := hp.D0
    have hy := hp.y0
    have hw := hp.hw.1
    unfold surcharge
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
      (by positivity)
  rw [hp.charge_cap hg ha]
  have := hp.u0
  have := hp.U0
  have := hp.y0
  have := hp.B0pos
  unfold norm book
  field_simp
  unfold Enough at h
  linarith only [h]

#print axioms raw_bound

end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
