module
public import Sharp.SplitHeat29CoolPrices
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
namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem rr_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.rr a :=
  mul_pos hp.norm_pos (hp.prices ha).1

theorem ll_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.ll a :=
  mul_pos hp.norm_pos (hp.prices ha).2

theorem sup_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.sup a :=
  mul_pos hp.norm_pos ((hp.prices ha).1.trans_le (hp.top ha).1)

theorem ll_eq (a : ℝ) : p.q*(p.ll a-p.anchor) = p.extra a := by
  have he : p.norm*(p.u^2*p.B0) = p.anchor := by
    have := hp.u0
    have := hp.B0pos
    have := hp.y0
    unfold norm anchor
    field_simp
  have := hp.hj.1
  rw [ll,l,mul_add,he]
  unfold extra q
  field_simp
  ring

theorem lead_eq : p.lead = p.L/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold lead L c
  field_simp

theorem slope_eq : p.slope = p.B/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold slope B c
  field_simp

theorem gap_eq : p.gap = p.C/(p.u*p.U) := by
  rw [gap,hp.slope_eq,hp.lead_eq,← sub_div]
  rfl

theorem β_eq : p.β = p.s*p.b/(2*p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold β b X
  field_simp

theorem V_eq : p.V = p.s*p.v/(2*p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  rw [V,hp.β_eq]
  unfold α v
  field_simp

theorem η_eq (ha : a ∈ Icc (2:ℝ) 3) :
    p.η a = p.E a/(p.u*p.U*p.l a) := by
  have := hp.u0
  have := hp.U0
  have := hp.norm_pos
  have := (hp.prices ha).2
  rw [η,hp.V_eq]
  unfold rr ll E
  field_simp

theorem heat_eq (g : ℝ) : p.heat g = p.H g/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  rw [heat,hp.slope_eq,hp.β_eq]
  unfold α' H c
  field_simp
  ring

end Good
end Tray

namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem hot_eq (g : ℝ) :
    p.hotRate g = p.hr g/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := hp.s0
  rw [hotRate,hp.β_eq,hp.V_eq]
  unfold c zz hr h
  field_simp
  ring

theorem cold_eq (g : ℝ) :
    p.coldRate g = p.cr g/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  rw [coldRate,hp.V_eq]
  unfold c zz cr
  field_simp
  ring

theorem base_eq :
    p.baseRate = p.base/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  rw [baseRate,hp.lead_eq,hp.β_eq]
  unfold c base
  field_simp
  ring

theorem tax_eq (a : ℝ) :
    p.surcharge a p.cap = p.norm*p.tax a/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := hp.n0
  unfold surcharge sup c cap tax taxNum
  field_simp
  ring

theorem mean_eq (g : ℝ) (ha : a ∈ Icc (2:ℝ) 3) :
    p.ll a/2*p.meanCost g a =
      p.norm*(p.l a*(2*p.L*p.B-p.L^2)*p.m g+2*p.L*p.E a)/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := (hp.prices ha).2
  rw [meanCost,hp.lead_eq,hp.slope_eq,hp.η_eq ha]
  unfold ll
  field_simp

theorem rest_eq (hg : g ∈ Icc (1/6:ℝ) (13/60)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.ll a/2*p.rest g a =
      p.norm*(p.j*(1-p.j)*(p.first g a^2/(p.M g*p.l a))+
        p.second g a^2/(p.N g*p.l a))/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := (hp.prices ha).2
  obtain ⟨_,hM,hN⟩ := hp.denom hg
  rw [rest,hp.gap_eq,hp.η_eq ha]
  unfold ll first second
  field_simp

end Good
end Tray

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

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
