module
public import Sharp.Charge28Bill
public import Sharp.Digits28Margin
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Digits.Term

def NH (x δ : ℝ) := lower x δ+(width x-ang x)/2+ang x*(3-2*δ)/2
def NC (x δ : ℝ) := 2*lower x δ+(width x-ang x)+ang x*δ
def RH (x δ : ℝ) :=
  (PH x δ-4*x^2*BH x δ)*VH x δ-(AH x δ-WH x δ)^2
def RC (x δ : ℝ) :=
  (PC x δ-8*x^2*BC x δ)*VC x δ-2*(AC x δ-WC x δ)^2
def guard (x δ : ℝ) :=
  (8*(y x)^2*lower x δ*higher x-(1+y x)*(3*x^3*NH x δ+3*x^2*NC x δ))*
    VH x δ*VC x δ*WH x δ*WC x δ -
  (1+y x)*lower x δ*higher x*(RH x δ*VC x δ*WC x δ+RC x δ*VH x δ*WH x δ)

theorem eval_ph (x δ : ℝ) : eval x δ (Digits.D3.ph X Y) = PH x δ := by
  norm_num [Digits.D3.ph,Digits.D3.b₀,Digits.D3.unit,Digits.D3.ratio,PH,allowanceH,bh,
    unit,y,baseH,Digits.D3.costH,eval]

theorem eval_pc (x δ : ℝ) : eval x δ (Digits.D3.pc X Y) = PC x δ := by
  norm_num [Digits.D3.pc,Digits.D3.b₁,Digits.D3.unit,Digits.D3.ratio,PC,allowanceC,bc,
    unit,y,baseC,Digits.D3.costC,eval]

theorem eval_rh (x δ : ℝ) : eval x δ (Digits.D3.rh X Y) = RH x δ := by
  norm_num [Digits.D3.rh,Digits.D3.wh,Digits.D3.ah,Digits.D3.vh,Digits.D3.bh,
    Digits.D3.heat,Digits.D3.z,Digits.D3.r,Digits.D3.ratio,
    RH,WH,AH,VH,BH,heat,z,R,y,eval_ph,eval]

theorem eval_rc (x δ : ℝ) : eval x δ (Digits.D3.rc X Y) = RC x δ := by
  norm_num [Digits.D3.rc,Digits.D3.wc,Digits.D3.ac,Digits.D3.vc,Digits.D3.bc,
    Digits.D3.heat,Digits.D3.z,Digits.D3.r,Digits.D3.ratio,
    RC,WC,AC,VC,BC,heat,z,R,y,eval_pc,eval]

theorem eval_guard (x δ : ℝ) : eval x δ (Digits.D3.margin X Y) = guard x δ := by
  norm_num [Digits.D3.margin,Digits.D3.wh,Digits.D3.wc,Digits.D3.vh,Digits.D3.vc,
    Digits.D3.bh,Digits.D3.bc,Digits.D3.heat,Digits.D3.z,Digits.D3.r,
    Digits.D3.lo,Digits.D3.hi,Digits.D3.ih,Digits.D3.ic,Digits.D3.width,Digits.D3.unit,
    Digits.D3.ang,Digits.D3.ratio,guard,WH,WC,VH,VC,BH,BC,heat,z,R,y,lower,higher,
    NH,NC,width,unit,ang,eval_rh,eval_rc,eval]

#print axioms eval_guard

end Prompt

end Dual

end
end Landau.Sharp
