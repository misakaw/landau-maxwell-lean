module
public import Sharp.Pivot28Ends
public import Sharp.Digits28PivotGrid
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Digits.Term

def shift (x r : ℝ) := 1/2-8*x-2*r/5
def extra (x _r : ℝ) := (11/2-70*x)*x^2
def limit (x r : ℝ) := r/15+x*(3/20+28*r/5+6*r^2/5)+x^2*(13+7*r+2*r^2)
def win (x r : ℝ) := 2*heat x (x*r)
def cold (x r : ℝ) := win x r+extra x r
def RH (x δ κ W : ℝ) :=
  (topH x δ κ-4*x^2*BH x δ)*VH x δ-(axH x δ κ-W)^2
def RC (x δ κ U : ℝ) :=
  (topC x δ κ-2*(κ-2*x)^2*BC x δ)*VC x δ-2*(axC x δ κ-U)^2

def net (x r : ℝ) :=
  let δ := x*r
  let κ := shift x r
  let W := win x r
  let U := cold x r
  (8*(y x)^2*lower x δ*higher x-(1+y x)*
    (2*κ*limit x r*lower x δ*higher x+extra x r*NC x δ))*VH x δ*VC x δ*W*U -
  (1+y x)*lower x δ*higher x*(RH x δ κ W*VC x δ*U+RC x δ κ U*VH x δ*W)

theorem eval_ph (x δ : ℝ) : eval x δ (Digits.D3.Pivot.ph X Y) = PH x δ := by
  norm_num [Digits.D3.Pivot.ph,Digits.D3.Pivot.b₀,Digits.D3.Pivot.unit,Digits.D3.Pivot.ratio,PH,allowanceH,bh,
    unit,y,baseH,Digits.D3.Pivot.costH,eval]

theorem eval_pc (x δ : ℝ) : eval x δ (Digits.D3.Pivot.pc X Y) = PC x δ := by
  norm_num [Digits.D3.Pivot.pc,Digits.D3.Pivot.b₁,Digits.D3.Pivot.unit,Digits.D3.Pivot.ratio,PC,allowanceC,bc,
    unit,y,baseC,Digits.D3.Pivot.costC,eval]

theorem eval_h (x r : ℝ) (u v : Digits.Term) :
    eval x r (Digits.D3.Pivot.ph u v) = PH (eval x r u) (eval x r v) :=
  (eval_plug x r (Digits.D3.Pivot.ph X Y) u v).trans (eval_ph _ _)
theorem eval_c (x r : ℝ) (u v : Digits.Term) :
    eval x r (Digits.D3.Pivot.pc u v) = PC (eval x r u) (eval x r v) :=
  (eval_plug x r (Digits.D3.Pivot.pc X Y) u v).trans (eval_pc _ _)

theorem eval_rh (x r : ℝ) (u v k W : Digits.Term) :
    eval x r (Digits.D3.Pivot.Bar.hotResid u v k W) =
      RH (eval x r u) (eval x r v) (eval x r k) (eval x r W) := by
  norm_num [Digits.D3.Pivot.Bar.hotResid,Digits.D3.Pivot.Bar.hfee,Digits.D3.Pivot.Bar.hx,
    Digits.D3.Pivot.ah,Digits.D3.Pivot.vh,Digits.D3.Pivot.bh,Digits.D3.Pivot.b₀,Digits.D3.Pivot.b₁,
    Digits.D3.Pivot.heat,Digits.D3.Pivot.z,Digits.D3.Pivot.r,Digits.D3.Pivot.ratio,
    RH,axH,topH,addH,bh,bc,AH,VH,BH,heat,Prompt.heat,bump,z,R,y,eval_h,eval]

theorem eval_rc (x r : ℝ) (u v k U : Digits.Term) :
    eval x r (Digits.D3.Pivot.Bar.coldResid u v k U) =
      RC (eval x r u) (eval x r v) (eval x r k) (eval x r U) := by
  norm_num [Digits.D3.Pivot.Bar.coldResid,Digits.D3.Pivot.Bar.cfee,Digits.D3.Pivot.Bar.cx,
    Digits.D3.Pivot.ac,Digits.D3.Pivot.vc,Digits.D3.Pivot.bc,Digits.D3.Pivot.b₀,Digits.D3.Pivot.b₁,
    Digits.D3.Pivot.heat,Digits.D3.Pivot.z,Digits.D3.Pivot.r,Digits.D3.Pivot.ratio,
    RC,axC,topC,addC,bh,bc,AC,VC,BC,heat,Prompt.heat,bump,z,R,y,eval_c,eval]

theorem eval_net (x r : ℝ) : eval x r (Digits.D3.Pivot.Bar.balance X Y) = net x r := by
  norm_num [Digits.D3.Pivot.Bar.balance,Digits.D3.Pivot.Bar.win,Digits.D3.Pivot.Bar.cold,
    Digits.D3.Pivot.Bar.limit,Digits.D3.Pivot.Bar.extra,Digits.D3.Pivot.Bar.shift,Digits.D3.Pivot.vh,Digits.D3.Pivot.vc,
    Digits.D3.Pivot.bh,Digits.D3.Pivot.bc,Digits.D3.Pivot.heat,Digits.D3.Pivot.z,Digits.D3.Pivot.r,
    Digits.D3.Pivot.lo,Digits.D3.Pivot.hi,Digits.D3.Pivot.ic,Digits.D3.Pivot.width,Digits.D3.Pivot.unit,
    Digits.D3.Pivot.ang,Digits.D3.Pivot.ratio,net,win,cold,limit,extra,shift,VH,VC,BH,BC,heat,Prompt.heat,bump,z,R,y,lower,
    higher,NC,width,unit,ang,eval_rh,eval_rc,eval]

#print axioms eval_net

end Prompt.Pivot

end Dual

end
end Landau.Sharp
