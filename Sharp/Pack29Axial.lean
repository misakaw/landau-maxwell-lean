module
public import Sharp.Pack29Rectangle
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial

open Expr

/-- Derivative of the normalized correction in the running fraction. -/
def price (x y j : Expr) : Expr :=
  (x*85-x^2*90+x^3*46-4+j*(4-50*x+150*x^2-60*x^3)+130*y*x^4)/20

/-- Running fraction, terminal width, reciprocal transverse dimension
and the normalized Taylor remainder are the four coordinates.
The last parameter selects one of the two adjoint weight endpoints. -/
def margin (x y j w k : Expr) : Expr :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let P := 2-s
  let K := 2*n-s*(2*n*(1+2*j)/3+s*w)
  let D := P+j*(P-s*K)
  let R := 1-s*D
  let M := 1+j*R
  let L := 2*u*U
  let a := 2*U*(n*(P-s*K)+u*y*(2-x))
  let b := 2*U*n*R+y*(2*u-U*x)
  let v := L*s*(2-x)-(2*u-U*x)
  let h := U*K*D+b*K-a*D
  let t := k*(1-x)*(1-2*y*U)
  let r := u-y*t
  let l := 2*U*u+j*t
  let V := (U*M-2*U*j*n*s*R+2*u*y-2*U*s-j*s*y*v)*l+2*j*r*s*v
  let F := 2*s*((h+y*u*(4-3*x)*L*K)^2+h^2)+8*s*y*v*h*K+8*s*y^2*v^2*K^2*D
  let G := 2*K*(D*V-M*l*b)^2+2*j*s^2*(2*U*K*D-h)^2*M*l^2+
    2*n*u^2*(U*(1-2*s)*D-b)^2*K*M*l^2
  4*u^3*y^3*(2+j*price x y j*P^2)*L^2*K^2*D^2*M*l-
    P^2*U*(j*r*F*D*M*l+y*K*G)

end Axial

end
end Landau.Sharp.Digits.Vector
