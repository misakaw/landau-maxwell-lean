module
public import Sharp.SplitHeat29FlamePay
public import Sharp.SplitHeat29FlameFinish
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
namespace Tray.Good
variable {p : Tray} {g : ℝ} (hp : p.Good)
include hp

theorem cap (hg : g ∈ Icc (1/10:ℝ) (1/4)) (hw : 8*p.w ≤ p.y^2) :
    p.topH g ≤ p.n*(2-3*p.y/5) := by
  have hy := hp.y0
  have hn := hp.n0
  have hj := hp.hj.1
  have he : p.KEnd g ≤ 2*p.n-p.y*(2*p.n/3) := by
    unfold KEnd
    linarith only [mul_nonneg hy.le (mul_nonneg hn.le hj.le),
      mul_nonneg (sq_nonneg p.y) (by linarith only [hg.1] : 0 ≤ g)]
  have hs : 0 ≤ p.KEnd g := by
    have h : 2*p.n*(1+2*p.j)/3+p.y*g ≤ 2 := by
      linarith only [mul_le_mul hp.n3 (show 1+2*p.j ≤ 5/3 by linarith only [hp.hj.2])
        (by linarith only [hj]) (by norm_num),mul_le_mul hp.hy.2 hg.2
        (by linarith only [hg.1]) (by norm_num)]
    have h₀ : 1 ≤ p.n := by unfold n; linarith only [hj]
    unfold KEnd
    linarith only [mul_le_mul_of_nonneg_left h hy.le,h₀,hp.hy.2]
  have hr : p.topR g ≤ 2 := by
    unfold topR span
    linarith only [hy,mul_nonneg hy.le hs]
  have hw' : 2*p.w ≤ p.y/15 := by
    linarith only [hw,mul_nonneg hy.le (sub_nonneg.mpr hp.hy.2),hy]
  unfold topH
  have h := mul_le_mul_of_nonneg_left hr hp.A0
  unfold A at h ⊢
  linarith only [he,h,mul_le_mul_of_nonneg_left hw' hn.le]

end Tray.Good

open Rectangle
variable {T δ g a : ℝ} {p : Tray} {k : Fin d}

theorem Feed.cap (v : Feed d δ T T p g a) (hk : diffusivity μ k = δ)
    (hw : 8*p.w ≤ p.y^2) :
    clockVar μ T k ≤ p.n*p.y^2*(2-3*p.y/5) := by
  rw [v.var_eq,v.mass_eq hk,v.good.hot_var v.full]
  linarith only [mul_le_mul_of_nonneg_left (v.good.cap v.heat hw) (sq_nonneg p.y)]

#print axioms Feed.cap

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
