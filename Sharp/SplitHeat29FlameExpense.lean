module
public import Sharp.SplitHeat29FlameScaled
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

def heatBill (g a : ℝ) :=
  p.rr a*(p.heat g)^2/(2*p.h g)+
    p.ll a/2*(p.q*p.lead^2+p.meanCost g a+p.rest g a)

def angularBill (g a : ℝ) :=
  p.c^2/2*(p.rr a*(1-p.m g)+p.ll a*(1+p.q*p.m g))

def hotQ (a : ℝ) := p.c*(p.ll a-2*p.rr a)
def coldQ (a : ℝ) := p.c*(p.j*p.rr a-p.n*p.ll a)

def drift (g a : ℝ) :=
  p.hotQ a*(-2*p.q*p.n*p.m g)+p.q*p.coldQ a*(2*p.n*p.m g)

def fixedFee (a : ℝ) := 2*(p.α*p.hotQ a + p.q*p.β*p.coldQ a)
def flowFee (a : ℝ) := 2*p.rr a*(2*p.V*p.c+4*p.V^2/p.s)
def rotateFee (a t : ℝ) := (p.q-1)*p.D*p.ll a/2+p.surcharge a t

def expense (g a t : ℝ) :=
  p.heatBill g a+p.angularBill g a+2*p.X*p.drift g a+
    (p.flowFee a+p.fixedFee a+p.rotateFee a t)

namespace Good
variable {p : Tray} (hp : p.Good)
include hp

theorem cancellation (g a : ℝ) :
    p.angularBill g a+2*p.X*p.drift g a+
      (p.flowFee a+p.fixedFee a+(p.q-1)*p.D*p.ll a/2)
    = p.meanRate a + p.rr a*p.hotRate g + p.ll a*p.coldRate g+
      p.q*p.ll a*(-4*p.s+2*p.s^2-2*p.c*p.β+1/2) := by
  have := hp.u0
  have := hp.s0
  have := hp.hj.1
  have he : p.α = p.β + p.V := by unfold V;ring
  unfold angularBill drift flowFee fixedFee meanRate hotRate coldRate
  rw [he]
  unfold hotQ coldQ zh zc q X c n m R zz
  field_simp
  unfold u
  ring

theorem remove_mean (g a t : ℝ) :
    p.expense g a t = p.meanRate a+p.q*p.anchor*p.baseRate+p.raw g a t := by
  have he : p.q*p.ll a = p.q*p.anchor+p.extra a := by linarith only [hp.ll_eq a]
  have hv := hp.cancellation g a
  have h := congrArg (fun z => z*p.baseRate) he
  unfold baseRate at h
  unfold expense heatBill rotateFee raw baseRate
  linarith only [hv,h]

end Good
end Tray

#print axioms Tray.Good.remove_mean

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
