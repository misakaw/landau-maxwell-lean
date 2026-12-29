module
public import Sharp.SplitHeat29WingAccount
public import Sharp.SplitHeat29WingTerms
public import Sharp.SplitHeat29WingSweep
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

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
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

open Rectangle
variable {t T δ a g : ℝ} {p : Tray}

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem anchor_deriv :
    HasDerivAt (Band.H0 (scale T)) (p.anchor*p.baseRate) t := by
  apply (Band.H0_deriv (scale T) t).congr_deriv
  rw [v.base_eq,v.clock_c,v.last]
  change p.U^2/p.y^2*(1/p.u)*p.baseRate=p.anchor*p.baseRate
  unfold Tray.anchor
  ring

theorem reserve_deriv : HasDerivAt (reserve d T δ) p.book t := by
  have he := (area_deriv (scale t/scale T) (scale T) (beta d)
    (Band.width d T δ)).comp t ((Chord.scale_ode t).div_const (scale T))
  apply (he.div_const (2*scale T*ratio d T δ*(1-scale T)^2)).congr_deriv
  rw [v.coord,v.index,v.price_base,v.current,v.rank,v.last]
  have := v.good.y0
  have := v.good.B0pos
  have := v.good.U0
  change charge p.x p.y p.j p.w*((2*1-2*p.s)/p.y)/(2*p.y*p.B0*p.U^2)=_
  unfold Tray.book
  field_simp
  unfold Tray.u
  ring

theorem principal_deriv : HasDerivAt (principal d T δ) (p.meanRate a) t := by
  let k : Fin d := ⟨0,by have := v.dim; omega⟩
  have hr := R' v.two k (high d T δ) (wc T) T t
  have hl := L' v.two (high d T δ) (wc T) T t
  apply (((Chord.scale_ode t).pow 2).mul ((hr.mul_const ((d:ℝ)-order d*δ)).add
    (hl.mul_const (order d*δ)))).congr_deriv
  rw [v.current,v.mass,v.trace,show R d (high d T δ) (wc T) T t = p.rr a from v.prices.1,
    show L d (high d T δ) (wc T) T t = p.ll a from v.prices.2,v.q]
  norm_num
  rw [v.current,show R d (high d T δ) (wc T) T t = p.rr a from v.prices.1,
    show L d (high d T δ) (wc T) T t = p.ll a from v.prices.2]
  have := v.good.hj.1
  unfold Tray.meanRate Tray.n Tray.u
  field_simp
  ring

theorem derivative : HasDerivAt (account d T δ) (p.price a) t := by
  apply ((v.principal_deriv.add (v.anchor_deriv.const_mul (order d))).add
    v.reserve_deriv).congr_deriv
  rw [v.q]
  unfold Tray.price Tray.q
  ring

theorem comparison : p.expense g a t ≤ p.price a := by
  rw [v.good.remove_mean,Tray.price]
  exact add_le_add le_rfl (v.good.raw_bound v.heat v.price v.time_cap)

end Feed
#print axioms Feed.comparison
#print axioms Feed.derivative

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
