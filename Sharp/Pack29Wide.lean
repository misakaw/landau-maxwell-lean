module
public import Sharp.Pack29Flame
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreFlame
open Expr

def wide_budget (x y j w : Expr) : Expr :=
  let n := 1+j
  let p := 2-y
  let U := 1-y
  let L := n*w
  let D := y*L
  let B := L+2*y*U
  let K := 2*n-y*(2*n*(1+2*j)/3+y*x)
  let R := p-y*K
  let h := K+L*R
  let Y₀ := 2*U^2-y
  let a := 2*U^2*L+2*n*(1-D)*R-B
  let c := (1-D)*Y₀*(4*(U^2-n*y*R)*p-Y₀*R)
  let v := 1+y/2+y^2/3
  let a := a+L*U^2*v
  let bill := y*U^3*L*(2+v*(1-4*y))/2
  let fee := 2*y*B*U^2*((54*y+93*w-90*w^2+260*y*w-1400*y*w^2+100*y*w*(1-10*y-8*w))/200)
  2*p^2*h*(4*y*B*U^2-bill-fee-(average))+U*(y*p^2*a^2+B*h*c)

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 390000 in
theorem wide_verify :
    verify ⟨170,3,15,9⟩ ⟨2,5,20⟩ ⟨0,1,10⟩ ⟨0,1,3⟩ ⟨0,1,8⟩
      (wide_budget X Y Z W) = true := by
  rfl

#print axioms wide_verify

end CoreFlame

end
end Landau.Sharp.Digits.Vector
