module
public import Sharp.SplitHeat29CoolLast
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
section
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def portion (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) (i : Fin d) :=
  2*Delta.α μ k T (Orbit.clock.u T) 0 0 i -
    weightsAt k T δ i*Delta.floor μ k T (Orbit.clock.u T) ((profile d T δ).shift k T i) 0 i

theorem complete_square {V P F : ℝ} (hv : 0 < V) (hp : 0 < P) (h : 1/P=2*F)
    (x b : ℝ) :
    2*(x/V) - P*(((x+F)/V)^2*V+b) = -(P*b+P*(x-F)^2/V) := by
  rw [div_eq_iff hp.ne'] at h
  field_simp
  linarith only [congrArg (fun a => x*a) h]

theorem portion_eq (hd : 2 ≤ d) (hm : Standard μ) (ht : 0 < T) (hδ : 0 ≤ δ)
    (k i : Fin d) :
    portion μ k T δ i =
      -(weightsAt k T δ i*((scale T)^2*Velocity.diagonal μ i)+
        weightsAt k T δ i*(Orbit.clock.u T*clockVarHalf μ T i-(profile d T δ).shift k T i)^2/
          clockVar μ T i) := by
  have h := complete_square (clockVar_pos hd hm ht i) (positive_weight ht hδ k i)
    (match_weight ht k i δ) (Orbit.clock.u T*clockVarHalf μ T i)
    ((scale T)^2*Velocity.diagonal μ i)
  have he : (-2*Orbit.clock.u T)^2*meanSq μ T i = (scale T)^2*Velocity.diagonal μ i := by
    have h1 : Real.exp (-2*T)=1-scale T := by rw [scale,sub_sub_cancel]
    have := remaining T
    rw [clk,meanSq,h1]
    field_simp
  simpa only [portion,Delta.floor,Delta.α,Delta.β,zero_mul,add_zero,he] using h

namespace Feed
variable (v : Feed d δ T T p g a)
include v

theorem var_eq (μ : Measure (Space d)) (i : Fin d) :
    clockVar μ T i = p.varAt g (Velocity.diagonal μ i) := by
  rw [clockVar,v.side,v.unit]
  rfl

theorem signal_eq (μ : Measure (Space d)) (i : Fin d) :
    Orbit.clock.u T * clockVarHalf μ T i = p.signal g (Velocity.diagonal μ i) := by
  rw [clockVarHalf,v.clock_X,v.side,v.unit,v.rel,Tray.signal]
  ring

theorem mass_eq (hk : diffusivity μ k = δ) : Velocity.diagonal μ k = p.zh := by
  rw [← v.mass,Tangent.axis_val v.two,hk,order]
  ring

theorem hot_portion (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) :
    portion μ k T δ k = -(p.rEnd*(p.y^2*p.zh)+p.gainH g) := by
  rw [portion_eq v.two hm v.time.1 hδ,v.signal_eq,v.var_eq,v.mass_eq hk,v.last]
  simp only [weightsAt,Dual.axis,ite_true,Profile.shift,SplitHeat.two,v.axial,v.last_high]
  rfl

end Feed
#print axioms Feed.hot_portion
end

section
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

theorem tangent_sq {V : ℝ} (hv : 0 < V) (s x : ℝ) :
    2*s*x-s^2*V ≤ x^2/V := by
  rw [le_div_iff₀ hv]
  linarith only [sq_nonneg (x-s*V)]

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
    portion μ k T δ i ≤ p.side g (Velocity.diagonal μ i) := by
  have hv : 0 < p.varAt g (Velocity.diagonal μ i) := by
    rw [← v.var_eq]
    exact clockVar_pos v.two hm v.time.1 i
  have hl : 0 < p.lEnd := div_pos v.good.U0 (pow_pos v.good.y0 _)
  rw [portion_eq v.two hm v.time.1 hδ,v.signal_eq,v.var_eq,v.last]
  simp only [weightsAt,Dual.axis,ite_eq_right hi,Profile.shift,SplitHeat.two,v.trans,v.last_low]
  unfold Tray.side Tray.share
  apply neg_le_neg
  rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tangent_sq hv _ _) hl.le)

theorem portions (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) :
    (∑ i, portion μ k T δ i) ≤
      -(p.rEnd*(p.y^2*p.zh)+p.gainH g)+p.q*p.side g p.D := by
  rw [← v.order_eq]
  exact Tangent.bound_affine v.two hm k (p.side g) (v.hot_portion hm hk hδ).le
    (fun _ hi => v.cold_portion hm hδ hi) (side_affine p g)
    (congrArg _ (v.D_eq hk))

theorem left_limit :
    principal d T δ T = p.y^2*(p.rEnd*p.zh + p.lEnd*p.zc) := by
  rw [principal,R,L,weight_top,weight_top,v.mass,v.trace,v.last_high,v.last_low,v.last]
  rfl

theorem balance (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) :
    account d T δ T+(∑ i, portion μ k T δ i) ≤ (d:ℝ)+19/20 := by
  have hd : (d:ℝ) = 1+p.q := v.d_eq
  rw [account,v.left_limit,v.order_eq,v.origin_cancel,hd]
  have h := v.portions hm hk hδ
  unfold Tray.side at h
  unfold Tray.zc
  have he := v.good.project_mean v.full g
  simp only [div_eq_mul_inv] at he
  simp only [div_eq_mul_inv]
  linarith only [v.last_reserve,he,h]

end Feed
#print axioms Feed.balance
#print axioms Feed.portions
end

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
