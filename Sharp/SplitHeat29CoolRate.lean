module
public import Sharp.SplitHeat29CoolGeom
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

theorem Jbound (ha : a ∈ Icc (2:ℝ) 3) :
    0 ≤ p.J a ∧ p.n*p.J a < p.u^2 := by
  have hy := sub_nonneg.mpr hp.sy
  have hs : p.y-p.s ≤ 1/2 := by linarith only [hp.hy.2,hp.s0]
  have hm := mul_le_mul hp.hj.2 hs hy (by norm_num)
  have ht := mul_le_mul hm ha.2 (by linarith only [ha.1]) (by norm_num)
  have hl : 0 ≤ p.u-p.j*(p.y-p.s)*a/4 := by linarith only [hp.u3,ht]
  have hu : p.u-p.j*(p.y-p.s)*a/4 ≤ p.u := by
    have := hp.hj.1
    have : 0 < a := by linarith only [ha.1]
    exact sub_le_self _ (by positivity)
  unfold J
  refine ⟨mul_nonneg hy hl,?_⟩
  rw [← mul_assoc,sq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (mul_nonneg hp.n0.le hy))
  exact (mul_lt_mul_of_pos_right
    (show p.n*(p.y-p.s) < p.u by
      unfold u
      linarith only [mul_le_mul_of_nonneg_right hp.n3 hy,hp.hy.2,hp.s0]) hp.u0)

theorem prices (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.r a ∧ 0 < p.l a := by
  obtain ⟨hj,hh⟩ := hp.Jbound ha
  have h := mul_nonneg hp.hj.1.le hj
  have hB := hp.B0pos
  unfold n at hh
  unfold r l e
  refine ⟨?_,?_⟩
  · linarith only [hh,h,mul_nonneg hj hB.le]
  have hh' : 0 < p.u^2-p.j*p.J a := by linarith only [hh,hj]
  linarith only [mul_pos hh' hB,h]

theorem top (ha : a ∈ Icc (2:ℝ) 3) : p.r a ≤ p.P a ∧ p.l a ≤ p.P a := by
  have ht := sub_pos.mpr (hp.Jbound ha).2
  have he : p.l a-p.r a = (p.u^2-p.n*p.J a)*(p.B0-1) := by
    unfold l r e n
    ring
  exact ⟨le_rfl,sub_nonpos.mp (he.trans_le
    (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hp.B0le)))⟩

end Good
end Tray

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
