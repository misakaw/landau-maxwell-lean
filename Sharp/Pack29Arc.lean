module
public import Sharp.Pack29Rectangle
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Tight
open Expr Set

def sign (s j z c g h : Expr) : Expr :=
  let u := 1-s
  let n := 1+j
  let d := 6*u*(2-s)
  let a := s*d+s^2*(6-5*s)*z
  let p := d-j*a
  let r := u^2*p^2
  let b := u*d^2-r
  let m := u^2*p*a
  let e := (1+2*j)*d^2
  let l := s*e-c*b
  let v := s*e+j*b
  let y := s*e+(j-c)*b+c*(1+2*j)*m
  2*(d^2+j*r)*(n*(g+h)+j*g^2)*l*v-
    n^2*p^2*s*(s*n*(1+2*j)*(6*d^2+j*r)*y-5*(n+j*g*u)*l*v)

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 330000 in
theorem v_early :
    verify ⟨270,26,13,7⟩ ⟨4,5,8⟩ ⟨0,1,3⟩ ⟨0,1,1⟩ ⟨0,1,1⟩
      (sign X Y Z 1 ((19:Expr)/20) ((7-50*(X-(1:Expr)/2))/20)) = true := by
  rfl

#print axioms v_early

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 330000 in
theorem v_middle :
    verify ⟨270,26,13,7⟩ ⟨16,25,40⟩ ⟨0,1,3⟩ ⟨0,1,1⟩ ⟨0,1,1⟩
      (sign X Y Z ((7:Expr)/8) ((19:Expr)/20) ((7-40*(X-(2:Expr)/5))/25)) = true := by
  rfl

#print axioms v_middle

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 330000 in
theorem v_outer :
    verify ⟨270,26,13,7⟩ ⟨5,12,15⟩ ⟨0,1,3⟩ ⟨0,1,1⟩ ⟨0,1,1⟩
      (sign X Y Z ((3:Expr)/4) 1 0) = true := by
  rfl

#print axioms v_outer

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 330000 in
theorem v_top :
    verify ⟨270,26,13,7⟩ ⟨25,32,40⟩ ⟨0,1,3⟩ ⟨0,1,1⟩ ⟨0,1,1⟩
      (sign X Y Z 1 1 0) = true := by
  rfl

#print axioms v_top

end Tight

end
end Landau.Sharp.Digits.Vector
