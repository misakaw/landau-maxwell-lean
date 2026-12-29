module
public import Sharp.SplitHeat29FlameAt
public import Sharp.SplitHeat29FlameIncrease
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

theorem high_gain (hs : p.s=p.y) (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    p.gainH g = p.topA g^2/(4*p.U*p.B0*p.topH g) := by
  have := hp.y0
  have := hp.U0
  have := hp.B0pos
  have := hp.end_pos hs hg
  rw [gainH,hp.hot_sig hs,hp.hot_var hs]
  unfold rEnd
  field_simp
  ring

theorem cold_gain (g : ℝ) :
    p.gainC g = p.topC g/(4*p.U*p.y*p.span^2) := by
  have := hp.y0
  have := hp.U0
  have := hp.span0
  unfold gainC lEnd tilt Yt Vt zt Wt topC
  field_simp
  ring

theorem terminal (hs : p.s=p.y) (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    Digits.Vector.CoreFlame.mean p.y p.j p.w/(2*p.y*p.B0*p.U^2) ≤
      2+p.ledger g p.low+p.gainC g-p.lim := by
  have := hp.y0
  have := hp.U0
  have := hp.span0
  have := hp.B0pos
  have := hp.end_pos hs hg
  have h := p.end_poly hp hg
  unfold surchargeEnd at h
  rw [ledger,hp.cold_gain]
  field_simp
  linarith only [h]

end Good
end Tray

open Rectangle
variable {p : Tray} {t T δ a g : ℝ}

namespace Feed
variable (v : Feed d δ T T p g a)
include v

theorem full : p.s = p.y := v.current.symm.trans v.last

theorem last_reserve : reserve d T δ T ≤ 2+p.ledger g (2*T/p.y)+p.gainC g-p.lim := by
  have hs := positive v.time.1
  rw [reserve,div_self hs.ne',total,v.index,v.price_base,v.rank,v.last]
  have hz : p.low ≤ 2*T/p.y := by
    rw [le_div_iff₀ v.good.y0,mul_comm]
    have h := lower_time v.time.1
    rw [v.last] at h
    exact h
  exact (v.good.terminal v.full v.heat).trans (sub_le_sub
    (add_le_add (add_le_add le_rfl (v.good.improve v.full v.heat hz)) le_rfl) le_rfl)

theorem origin_cancel : Band.H0 (scale T) T = 1+p.lEnd*p.Yt^2/p.Vt := by
  have := v.good.y0
  have := v.good.U0
  have := v.good.span0
  rw [Band.H0,v.clock_c,Tray.u_end v.full,v.last]
  change p.U^2/(2*p.y^2)*((2/p.U^2+2/p.U-5/2)*(1/p.U-1)-(2/p.U)*((1/p.U)^2-1)+
    ((1/p.U)^3-1)/2+2*p.y) = _
  unfold Tray.lEnd Tray.Yt Tray.Vt Tray.topY
  field_simp
  unfold Tray.U Tray.span
  ring
end Feed
#print axioms Feed.last_reserve
#print axioms Feed.origin_cancel

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
