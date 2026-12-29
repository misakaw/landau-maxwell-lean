module
public import Sharp.Pack29WideCert
public import Sharp.SplitHeat29FlameCold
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
variable (p : Tray)

theorem wide_end (hp : p.Good) {g : ℝ} (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    0 ≤ 2*p.span^2*p.topH g*(4*p.y*p.B0*p.U^2-
        p.surchargeEnd p.low-2*p.y*p.B0*p.U^2*(wide p.y p.w)-Digits.Vector.CoreFlame.mean p.y p.j p.w)+
      p.U*(p.y*p.span^2*(p.enhanced g p.low)^2+p.B0*p.topH g*p.topC g) :=
  cert_wide hg (Ioc_subset_Icc_self hp.hy) (Ioc_subset_Icc_self hp.hj) hp.hw

namespace Good
variable {p : Tray} {g : ℝ} (hp : p.Good)
include hp

theorem wide_terminal (hs : p.s=p.y) (hg : g ∈ Icc (1/10:ℝ) (1/4)) :
    Digits.Vector.CoreFlame.mean p.y p.j p.w/(2*p.y*p.B0*p.U^2) ≤
      2+p.ledger g p.low+p.gainC g-wide p.y p.w := by
  have := hp.y0
  have := hp.U0
  have := hp.span0
  have := hp.B0pos
  have := hp.end_pos hs hg
  have h := p.wide_end hp hg
  unfold surchargeEnd at h
  rw [ledger,hp.cold_gain]
  field_simp
  linarith only [h]

end Good
end Tray

open Rectangle
variable {p : Tray} {T δ a g : ℝ} {k : Fin d}

namespace Feed
variable (v : Feed d δ T T p g a)
include v

theorem wide_reserve : reserve d T δ T ≤ 2+p.ledger g (2*T/p.y)+p.gainC g-wide p.y p.w := by
  have hs := positive v.time.1
  rw [reserve,div_self hs.ne',total,v.index,v.price_base,v.rank,v.last]
  have hz : p.low ≤ 2*T/p.y := by
    rw [le_div_iff₀ v.good.y0,mul_comm]
    have h := lower_time v.time.1
    rw [v.last] at h
    exact h
  exact (v.good.wide_terminal v.full v.heat).trans (sub_le_sub
    (add_le_add (add_le_add le_rfl (v.good.improve v.full v.heat hz)) le_rfl) le_rfl)

theorem wide_balance (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) (S : ℝ) :
    account d T δ T+((∑ i, Band.portion μ k T δ i) -
        Hot.benefit μ k T (Orbit.clock.u T) ((Band.profile T δ).shift k T)
          (Band.weightsAt k T δ) (T*Real.exp (-2*T)*δ)) +
      S + Hot.cost (Band.weightsAt k T δ k) T δ ≤ (d:ℝ)+1 + (S-wide p.y p.w) := by
  have hd : (d:ℝ) = 1+p.q := v.d_eq
  rw [account,v.left_limit,v.order_eq,v.origin_cancel,hd]
  have h := v.portions hm hk hδ
  unfold Tray.side at h
  unfold Tray.zc
  have he := v.good.project_mean v.full g
  simp only [div_eq_mul_inv] at he
  simp only [div_eq_mul_inv]
  have hr := v.wide_reserve
  have hnet := v.account_gain hk
  simp only [div_eq_mul_inv] at hr hnet
  linarith only [hr,he,h,hnet]

end Feed

#print axioms Feed.wide_reserve
#print axioms Feed.wide_balance

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
