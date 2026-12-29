module
public import Sharp.SplitHeat29FlameTray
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

theorem y0 : 0 < p.y := hp.hy.1
theorem U0 : 0 < p.U := by unfold U; linarith only [hp.hy.2]
theorem s0 : 0 < p.s := mul_pos hp.hx.1 hp.y0
theorem sy : p.s ≤ p.y := mul_le_of_le_one_left hp.y0.le hp.hx.2
theorem s3 : p.s ≤ 1/3 := hp.sy.trans (by linarith only [hp.hy.2])
theorem u0 : 0 < p.u := by unfold u; linarith only [hp.s3]
theorem u3 : 2/3 ≤ p.u := by unfold u; linarith only [hp.s3]
theorem n0 : 0 < p.n := by unfold n; linarith only [hp.hj.1]
theorem n3 : p.n ≤ 4/3 := by unfold n; linarith only [hp.hj.2]
theorem A0 : 0 ≤ p.A := mul_nonneg hp.n0.le hp.hw.1
theorem D0 : 0 ≤ p.D := mul_nonneg hp.y0.le hp.A0
theorem D1 : p.D ≤ 4/9 := by
  have ha : p.A ≤ p.n := mul_le_of_le_one_right hp.n0.le (by linarith only [hp.hw.2])
  have := mul_le_mul hp.hy.2 (ha.trans hp.n3) hp.A0 (by norm_num)
  unfold D
  linarith only [this]

theorem B0pos : 0 < p.B0 :=
  add_pos_of_nonneg_of_pos hp.A0 (mul_pos (mul_pos (by norm_num) hp.y0) hp.U0)

theorem Kbound (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    1 ≤ p.K g ∧ p.K g ≤ 8/3 := by
  have he : 2*p.n*(1+2*p.j) ≤ (8/3)*(5/3) :=
    mul_le_mul (by linarith only [hp.n3]) (by linarith only [hp.hj.2])
      (by linarith only [hp.hj.1]) (by norm_num)
  have hg' := mul_le_mul hp.s3 hg.2 (by linarith only [hg.1]) (by norm_num)
  have hl : 0 ≤ 2*p.n*(1+2*p.j)/3+p.s*g := by
    have := hp.n0
    have := hp.hj.1
    have := hp.s0
    have : 0 < g := by linarith only [hg.1]
    positivity
  have hu := mul_le_mul hp.s3 (show 2*p.n*(1+2*p.j)/3+p.s*g ≤ 2 by
    linarith only [he,hg']) hl (by norm_num)
  unfold K
  have h1 : 1 ≤ p.n := le_add_of_nonneg_right hp.hj.1.le
  constructor
  · linarith only [hu,h1]
  · linarith only [hp.n3,mul_nonneg hp.s0.le hl]

theorem Zbound (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 < p.Z g ∧ p.Z g ≤ 2/3 := by
  have hK : 0 ≤ p.K g := zero_le_one.trans (hp.Kbound hg).1
  have hu := mul_le_mul hp.s3 (hp.Kbound hg).2 hK (by norm_num)
  unfold Z width
  constructor
  · exact mul_pos hp.s0 (by linarith only [hp.s3,hu])
  · exact (mul_le_mul_of_nonneg_left (show 2-p.s-p.s*p.K g ≤ 2 by
      linarith only [hp.s0,mul_nonneg hp.s0.le hK]) hp.s0.le).trans (by linarith only [hp.s3])

theorem Rbound (hg : g ∈ Icc (1/10:ℝ) (1/4)) : 0 < p.R g ∧ p.R g < 1 := by
  have hjz := mul_le_mul hp.hj.2 (hp.Zbound hg).2 (hp.Zbound hg).1.le (by norm_num)
  unfold R
  constructor
  · linarith only [hjz,pow_le_pow_left₀ (by norm_num) hp.u3 2]
  have hu : p.u < 1 := by unfold u; linarith only [hp.s0]
  have := pow_lt_one₀ hp.u0.le hu (by decide : 2 ≠ 0)
  linarith only [this,mul_pos hp.hj.1 (hp.Zbound hg).1]

theorem denom (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 < p.h g ∧ 0 < p.M g ∧ 0 < p.N g := by
  obtain ⟨hr,hr'⟩ := hp.Rbound hg
  have h₀ := mul_nonneg hp.D0 hr.le
  have h₁ := mul_le_of_le_one_right hp.D0 hr'.le
  have hj := mul_pos hp.hj.1 hr
  unfold h m M N
  exact ⟨by linarith only [hr',h₀],by linarith only [hj],by linarith only [hj,h₁,hp.D1]⟩

end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
