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
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def Tray.side (p : Tray) (g z : ℝ) :=
  -(p.lEnd*(p.y^2*z)+p.lEnd*p.share g p.β z)

theorem side_affine (p : Tray) (g z : ℝ) :
    p.side g z = p.side g 0 + z*(p.side g 1-p.side g 0) := by
  unfold Tray.side Tray.share Tray.signal Tray.varAt Tray.tempAt
  ring

namespace Feed
variable (v : Feed d δ T T p g a)
include v

theorem cold_portion (hm : Standard μ) (hδ : 0 ≤ δ) (hi : i ≠ k) :
    Band.portion μ k T δ i ≤ p.side g (Velocity.diagonal μ i) := by
  have hv : 0 < p.varAt g (Velocity.diagonal μ i) := by
    rw [← v.var_eq]
    exact clockVar_pos v.two hm v.time.1 i
  have hl : 0 < p.lEnd := div_pos v.good.U0 (pow_pos v.good.y0 _)
  rw [Band.portion_eq v.two hm v.time.1 hδ,v.signal_eq,v.var_eq,v.last]
  simp only [Band.weightsAt,Dual.axis,ite_eq_right hi,Profile.shift,SplitHeat.two,v.trans,v.last_low]
  unfold Tray.side Tray.share
  apply neg_le_neg
  rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Band.tangent_sq hv _ _) hl.le)

theorem portions (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) :
    (∑ i, Band.portion μ k T δ i) ≤
      -(p.rEnd*(p.y^2*p.zh)+p.gainH g)+p.q*p.side g p.D := by
  rw [← v.order_eq]
  exact Tangent.bound_affine v.two hm k (p.side g) (v.hot_portion hm hk hδ).le
    (fun _ hi => v.cold_portion hm hδ hi) (side_affine p g)
    (congrArg _ (v.D_eq hk))

theorem left_limit :
    Band.principal d T δ T = p.y^2*(p.rEnd*p.zh + p.lEnd*p.zc) := by
  rw [Band.principal,R,L,weight_top,weight_top,v.mass,v.trace,v.last_high,v.last_low,v.last]
  rfl

theorem account_gain (hk : diffusivity μ k = δ) :
    p.gainH g + Hot.benefit μ k T (Orbit.clock.u T) ((Band.profile T δ).shift k T)
        (Band.weightsAt k T δ) (T*Real.exp (-2*T)*δ) -
      Hot.cost (Band.weightsAt k T δ k) T δ = p.ledger g (2*T/p.y) := by
  have := v.good.y0
  have := v.good.U0
  have := v.good.B0pos
  have := v.good.end_pos v.full v.heat
  rw [v.good.high_gain v.full v.heat,Hot.benefit,Hot.cost,
    v.final_unit,v.signal_eq,v.var_eq,v.mass_eq hk]
  simp only [Band.weightsAt,Dual.axis,ite_true,Profile.shift,SplitHeat.two,v.axial,v.last_high]
  rw [v.good.hot_sig v.full,v.good.hot_var v.full,v.width]
  unfold Tray.ledger Tray.enhanced Tray.D
  field_simp
  unfold Tray.U
  ring

theorem balance (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) (S : ℝ) :
    account d T δ T+((∑ i, Band.portion μ k T δ i) -
        Hot.benefit μ k T (Orbit.clock.u T) ((Band.profile T δ).shift k T)
          (Band.weightsAt k T δ) (T*Real.exp (-2*T)*δ)) +
      S + Hot.cost (Band.weightsAt k T δ k) T δ ≤ (d:ℝ)+1 + (S-p.lim) := by
  have hd : (d:ℝ) = 1+p.q := v.d_eq
  rw [account,v.left_limit,v.order_eq,v.origin_cancel,hd]
  have h := v.portions hm hk hδ
  unfold Tray.side at h
  unfold Tray.zc
  have he := v.good.project_mean v.full g
  simp only [div_eq_mul_inv] at he
  simp only [div_eq_mul_inv]
  have hr := v.last_reserve
  have hnet := v.account_gain hk
  simp only [div_eq_mul_inv] at hr hnet
  linarith only [hr,he,h,hnet]

end Feed
#print axioms Feed.balance
#print axioms Feed.portions

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
