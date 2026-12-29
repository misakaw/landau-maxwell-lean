module
public import Sharp.SplitHeat29CoolScaled
public import Sharp.SplitHeat29CoolSweep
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
namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem charge_cap (hg : g ∈ Icc (1/6:ℝ) (13/60)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.raw g a p.cap = p.norm * p.total g a / (2*p.u^2*p.U^2) := by
  rw [raw,mul_add (p.ll a / 2),hp.mean_eq g ha,hp.rest_eq hg ha,hp.hot_eq,hp.cold_eq,
    hp.base_eq,hp.tax_eq,hp.heat_eq]
  unfold rr ll extra total small plain
  ring

theorem raw_bound (hg : g ∈ Icc (1/6:ℝ) (13/60)) (ha : a ∈ Icc (2:ℝ) 3)
    {t : ℝ} (ht : t ≤ p.cap) : p.raw g a t ≤ p.book := by
  have h := hp.enough hg ha
  apply le_trans (b:=p.raw g a p.cap)
  · unfold raw
    refine add_le_add le_rfl ?_
    have hsup := hp.sup_pos ha
    have hj : 0 ≤ 1-p.j := by linarith only [hp.hj.2]
    have hd := hp.D0
    have hn := hp.n0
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

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
