module
public import Sharp.Boost28Bill
public import Sharp.Digits28BoostMargin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Boost
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Digits.Term

def RH (x δ : ℝ) :=
  (PH x δ-4*x^2*BH x δ)*VH x δ-(AH x δ-WH x δ)^2
def RC (x δ : ℝ) :=
  (PC x δ-8*x^2*BC x δ)*VC x δ-2*(AC x δ-WC x δ)^2
def guard (x δ : ℝ) :=
  (8*(y x)^2*lower x δ*higher x-(1+y x)*(3*x^2*NC x δ))*
    VH x δ*VC x δ*WH x δ*WC x δ -
  (1+y x)*lower x δ*higher x*(RH x δ*VC x δ*WC x δ+RC x δ*VH x δ*WH x δ)

theorem eval_ph (x δ : ℝ) : eval x δ (Digits.D3.Boost.ph X Y) = PH x δ := by
  norm_num [Digits.D3.Boost.ph,Digits.D3.Boost.b₀,Digits.D3.Boost.unit,Digits.D3.Boost.ratio,PH,allowanceH,bh,
    unit,y,baseH,Digits.D3.Boost.costH,eval]

theorem eval_pc (x δ : ℝ) : eval x δ (Digits.D3.Boost.pc X Y) = PC x δ := by
  norm_num [Digits.D3.Boost.pc,Digits.D3.Boost.b₁,Digits.D3.Boost.unit,Digits.D3.Boost.ratio,PC,allowanceC,bc,
    unit,y,baseC,Digits.D3.Boost.costC,eval]

theorem eval_rh (x δ : ℝ) : eval x δ (Digits.D3.Boost.rh X Y) = RH x δ := by
  norm_num [Digits.D3.Boost.rh,Digits.D3.Boost.wh,Digits.D3.Boost.ah,Digits.D3.Boost.vh,Digits.D3.Boost.bh,
    Digits.D3.Boost.heat,Digits.D3.Boost.z,Digits.D3.Boost.r,Digits.D3.Boost.ratio,
    RH,WH,AH,VH,BH,heat,Prompt.heat,bump,z,R,y,eval_ph,eval]

theorem eval_rc (x δ : ℝ) : eval x δ (Digits.D3.Boost.rc X Y) = RC x δ := by
  norm_num [Digits.D3.Boost.rc,Digits.D3.Boost.wc,Digits.D3.Boost.ac,Digits.D3.Boost.vc,Digits.D3.Boost.bc,
    Digits.D3.Boost.heat,Digits.D3.Boost.z,Digits.D3.Boost.r,Digits.D3.Boost.ratio,
    RC,WC,AC,VC,BC,heat,Prompt.heat,bump,z,R,y,eval_pc,eval]

theorem eval_guard (x δ : ℝ) : eval x δ (Digits.D3.Boost.margin X Y) = guard x δ := by
  norm_num [Digits.D3.Boost.margin,Digits.D3.Boost.wh,Digits.D3.Boost.wc,Digits.D3.Boost.vh,Digits.D3.Boost.vc,
    Digits.D3.Boost.bh,Digits.D3.Boost.bc,Digits.D3.Boost.heat,Digits.D3.Boost.z,Digits.D3.Boost.r,
    Digits.D3.Boost.lo,Digits.D3.Boost.hi,Digits.D3.Boost.ic,Digits.D3.Boost.width,Digits.D3.Boost.unit,
    Digits.D3.Boost.ang,Digits.D3.Boost.ratio,guard,WH,WC,VH,VC,BH,BC,heat,Prompt.heat,bump,z,R,y,lower,higher,
    NC,width,unit,ang,eval_rh,eval_rc,eval]

#print axioms eval_guard

end Prompt.Boost

end Dual

end
end Landau.Sharp
