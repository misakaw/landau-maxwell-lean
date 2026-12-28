module
public import Sharp.Slide28Ends
public import Sharp.Digits28Slide
public import Sharp.Digits28Swap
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Digits.Term

def shift (x r : ℝ) := (1-6*x-r)/2
def extra (x r : ℝ) := (13/2-40*x-3*r)*x^2
def limit (x r : ℝ) := (1/12+4*x)*r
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

theorem eval_h (x r : ℝ) (u v : Digits.Term) :
    eval x r (Digits.D3.ph u v) = PH (eval x r u) (eval x r v) :=
  (eval_plug x r (Digits.D3.ph X Y) u v).trans (eval_ph _ _)
theorem eval_c (x r : ℝ) (u v : Digits.Term) :
    eval x r (Digits.D3.pc u v) = PC (eval x r u) (eval x r v) :=
  (eval_plug x r (Digits.D3.pc X Y) u v).trans (eval_pc _ _)

theorem eval_rh (x r : ℝ) (u v k W : Digits.Term) :
    eval x r (Digits.D3.Slide.hotResid u v k W) =
      RH (eval x r u) (eval x r v) (eval x r k) (eval x r W) := by
  norm_num [Digits.D3.Slide.hotResid,Digits.D3.Slide.hfee,Digits.D3.Slide.hx,
    Digits.D3.ah,Digits.D3.vh,Digits.D3.bh,Digits.D3.b₀,Digits.D3.b₁,
    Digits.D3.heat,Digits.D3.z,Digits.D3.r,Digits.D3.ratio,
    RH,axH,topH,addH,bh,bc,AH,VH,BH,heat,z,R,y,eval_h,eval]

theorem eval_rc (x r : ℝ) (u v k U : Digits.Term) :
    eval x r (Digits.D3.Slide.coldResid u v k U) =
      RC (eval x r u) (eval x r v) (eval x r k) (eval x r U) := by
  norm_num [Digits.D3.Slide.coldResid,Digits.D3.Slide.cfee,Digits.D3.Slide.cx,
    Digits.D3.ac,Digits.D3.vc,Digits.D3.bc,Digits.D3.b₀,Digits.D3.b₁,
    Digits.D3.heat,Digits.D3.z,Digits.D3.r,Digits.D3.ratio,
    RC,axC,topC,addC,bh,bc,AC,VC,BC,heat,z,R,y,eval_c,eval]

theorem eval_net (x r : ℝ) : eval x r (Digits.D3.Slide.balance X Y) = net x r := by
  norm_num [Digits.D3.Slide.balance,Digits.D3.Slide.win,Digits.D3.Slide.cold,
    Digits.D3.Slide.limit,Digits.D3.Slide.extra,Digits.D3.Slide.shift,Digits.D3.vh,Digits.D3.vc,
    Digits.D3.bh,Digits.D3.bc,Digits.D3.heat,Digits.D3.z,Digits.D3.r,
    Digits.D3.lo,Digits.D3.hi,Digits.D3.ic,Digits.D3.width,Digits.D3.unit,
    Digits.D3.ang,Digits.D3.ratio,net,win,cold,limit,extra,shift,VH,VC,BH,BC,heat,z,R,y,lower,
    higher,NC,width,unit,ang,eval_rh,eval_rc,eval]

#print axioms eval_net

end Prompt.Slide

end Dual

end
end Landau.Sharp
