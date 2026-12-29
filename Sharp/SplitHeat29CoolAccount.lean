module
public import Sharp.SplitHeat29CoolPrices
public import Sharp.SplitHeat29BandArea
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
open Band (H0 H0_deriv)
open Rectangle

def area (x y j w : ℝ) :=
  b0 y j w*x^1/1+
    b1 y j w*x^2/2+
    b2 y j w*x^3/3+
    b3 y j w*x^4/4+
    b4 y j w*x^5/5+
    b5 y j w*x^6/6+
    b6 y j w*x^7/7

theorem origin (y j w : ℝ) : area 0 y j w = 0 := by simp [area]

theorem total (y j w : ℝ) :
    area 1 y j w = Digits.Vector.CoreCool.mean y j w := by
  simp [area,Digits.Vector.CoreCool.mean]

theorem area_deriv (x y j w : ℝ) : HasDerivAt (fun z => area z y j w)
    (charge x y j w) x := by
  have h := hasDerivAt_id' x
  apply (((((((((h.pow 1).const_mul (b0 y j w)).div_const 1).add
    (((h.pow 2).const_mul (b1 y j w)).div_const 2)).add
    (((h.pow 3).const_mul (b2 y j w)).div_const 3)).add
    (((h.pow 4).const_mul (b3 y j w)).div_const 4)).add
    (((h.pow 5).const_mul (b4 y j w)).div_const 5)).add
    (((h.pow 6).const_mul (b5 y j w)).div_const 6)).add
    (((h.pow 7).const_mul (b6 y j w)).div_const 7)).congr_deriv
  unfold charge
  norm_num
  ring

open Rectangle
variable {t T δ a g : ℝ} {p : Tray}


def principal (d : ℕ) (T δ t : ℝ) :=
  (scale t)^2*(R d (high d T δ) (wc T) T t*((d:ℝ)-order d*δ) +
    L d (high d T δ) (wc T) T t*(order d*δ))

def reserve (d : ℕ) (T δ t : ℝ) :=
  area (scale t/scale T) (scale T) (beta d) δ /
    (2*scale T*ratio d T δ*(1-scale T)^2)

def account (d : ℕ) (T δ t : ℝ) :=
  principal d T δ t+order d*H0 (scale T) t+reserve d T δ t

theorem initial (d : ℕ) (T δ : ℝ) : account d T δ 0 = 0 := by
  have hc : Orbit.clock.c 0 = 1 := by
    change Real.exp (2*0)=1
    simp
  simp [account,principal,reserve,H0,hc,scale,origin]

theorem smooth (d : ℕ) (T δ : ℝ) : Continuous (account d T δ) := by
  have hi := (fun t => H0_deriv (scale T) t)
  have h : Continuous (H0 (scale T)) := continuous_iff_continuousAt.mpr
    (fun x => (hi x).continuousAt)
  have hA : Continuous (fun x => area x (scale T) (beta d) δ) :=
    continuous_iff_continuousAt.mpr (fun x => (area_deriv _ _ _ _).continuousAt)
  have hs : Continuous scale :=
    continuous_iff_continuousAt.mpr (fun x => (Chord.scale_ode x).continuousAt)
  unfold account principal reserve R L BeamModel.weight
  apply Continuous.add
  · fun_prop
  exact (hA.comp (hs.div_const (scale T))).div_const _

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem coord : scale t/scale T = p.x := by
  rw [v.current,v.last,Tray.s,mul_div_cancel_right₀ _ v.good.y0.ne']

theorem mass : (d:ℝ)-order d*δ = p.zh := by
  have := v.good.hj.1
  rw [v.d_eq,v.q,v.width]
  unfold Tray.zh Tray.q Tray.n
  field_simp
  ring

theorem trace : order d*δ = p.zc := by
  rw [v.q,v.width]
  rfl

theorem base_eq : Band.base (scale T) t = p.baseRate := by
  rw [Band.base,v.last,v.clock_c,v.current]
  have := v.good.U0
  have := v.good.u0
  change 2/p.U^2+2/p.U-4*(1/p.u)/p.U+3*(1/p.u)^2/2-5/2+2*p.u^2=_
  unfold Tray.baseRate Tray.lead Tray.c Tray.β Tray.X
  field_simp
  unfold Tray.u Tray.U
  ring
end Feed

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
