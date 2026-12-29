module
public import Sharp.SplitHeat29FlameLast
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

theorem lower_time {T : ℝ} (ht : 0 < T) :
    scale T*(1+scale T/2+scale T^2/3) ≤ 2*T := by
  refine Rectangle.compare (f:=fun t => scale t*(1+scale t/2+scale t^2/3))
    (g:=fun t => 2*t) ht 0 ?_
    (fun t => (Chord.scale_ode t).mul ((((Chord.scale_ode t).div_const 2).const_add 1).add
       (((Chord.scale_ode t).pow 2).div_const 3)))
    (fun t => (hasDerivAt_id' t).const_mul 2) ?_
  · simp [scale]
  intro s hs
  norm_num
  linarith only [pow_pos (positive hs.1) 3]

namespace Tray.Good
variable {p : Tray} {g z : ℝ} (hp : p.Good)
include hp

theorem end_shape (hs : p.s=p.y) (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    p.topH g ≤ 2*p.topA g := by
  have hK : p.K g = p.KEnd g := by unfold K KEnd; rw [hs]
  have hk := hp.Kbound hg
  rw [hK] at hk
  have ha : p.A ≤ 1/6 :=
    (mul_le_mul hp.n3 hp.hw.2 hp.hw.1 (by norm_num)).trans (by norm_num)
  have hd : p.D ≤ 1/60 :=
    (mul_le_mul hp.hy.2 ha hp.A0 (by norm_num)).trans (by norm_num)
  have hn : 1 ≤ p.n := by unfold n; linarith only [hp.hj.1]
  have he : 3/2 ≤ p.topR g ∧ p.topR g ≤ 2 := by
    unfold topR span
    constructor <;> linarith only [mul_le_mul hp.hy.2 hk.2 (by linarith only [hk.1])
      (by norm_num),mul_pos hp.y0 (by linarith only [hk.1] : 0 < p.KEnd g),hp.hy.2,hp.y0]
  have hf : 2 ≤ 2*p.n*(1-p.D)*p.topR g := by
    have h : 19/10 ≤ 2*p.n*(1-p.D) := by
      linarith only [mul_le_mul (show (2:ℝ) ≤ 2*p.n by linarith only [hn])
        (show 59/60 ≤ 1-p.D by linarith only [hd]) (by norm_num) (by linarith only [hn])]
    linarith only [mul_le_mul h he.1 (by norm_num) (by linarith only [h])]
  have hu : p.U ≤ 1 := by unfold U; linarith only [hp.y0]
  have hb : p.B0 ≤ 2/5 := by
    unfold B0
    linarith only [ha,mul_le_mul (show 2*p.y ≤ 1/5 by linarith only [hp.hy.2]) hu
      hp.U0.le (by norm_num)]
  unfold topH topA
  linarith only [mul_le_mul ha he.2 (by linarith only [he.1]) (by norm_num),
    hk.2,hb,hf,mul_nonneg (show 0 ≤ 2*p.U^2 by positivity) hp.A0]

theorem improve (hs : p.s=p.y) (hg : g ∈ Icc (1/10:ℝ) (1/4))
    (hz : p.low ≤ z) : p.ledger g p.low ≤ p.ledger g z := by
  have hy := hp.y0
  have hu := hp.U0
  have ha := hp.A0
  have hb := hp.B0pos
  have hh := hp.end_pos hs hg
  have hx : 0 ≤ p.low := by unfold low; positivity
  have hc : 0 ≤ 2*p.topA g+p.A*p.U^2*(z+p.low)-p.topH g*(1-4*p.y) := by
    have hz' := hx.trans hz
    linarith only [hp.end_shape hs hg,mul_pos hh hy,
      show 0 ≤ p.A*p.U^2*(z+p.low) by positivity]
  apply sub_nonneg.mp
  rw [show p.ledger g z-p.ledger g p.low =
    p.A*p.U/(4*p.B0*p.topH g)*(z-p.low)*
      (2*p.topA g+p.A*p.U^2*(z+p.low)-p.topH g*(1-4*p.y)) by
        unfold ledger enhanced
        field_simp
        ring]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz)) hc

end Tray.Good
#print axioms lower_time
#print axioms Tray.Good.improve

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
