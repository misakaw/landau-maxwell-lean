module
public import Sharp.Pack29Rectangle
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreFlame
open Expr

def d0 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((((((1127389)*j+(3985001)*w-240379)*j+((206061409)*w-13933589)*w+77306)*y+(((-1733945)*w-107281)*j+((-4553961)*w-588616)*w-266975)*j+((-40402562)*w+2193611)*w-187803)*y+((((-930206)*w+215885)*w+14400)*j+((688482)*w+254413)*w+196820)*j+((2309860)*w+192276)*w+241674)*y+((((249480)*w+24788)*w-5000)*j+((35543)*w-16817)*w-65000)*j+((14696)*w-77638)*w-140000)*y+((((-9972)*w-10000)*w)*j+((-19401)*w-35000)*w+10000)*j+((-9490)*w-25000)*w+30000)*y+((10000)*w)*j+(10000)*w)/10000

def d1 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((((3684518)*j+(-9046783)*w+2039982)*y+((-1531450)*j+(391989)*w-2145530)*j+((4483408)*w+3276090)*w-2118323)*y+(((-1163702)*w+426758)*j+((-937870)*w-172304)*w+1257622)*j+((1562865)*w-1703409)*w+1029605)*y+((((-615331)*w+346855)*w-40000)*j+((310153)*w+490132)*w-430000)*j+((12642)*w+371505)*w-310000)*y+((((-13285)*w-40000)*w)*j+((2477)*w-90000)*w+60000)*j+((4)*w-50000)*w+60000)*y)/10000

def d2 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((((-1499261)*j+(9111431)*w-893205)*y+((-26231)*j+(-942377)*w-99713)*j+((-2004000)*w-8415368)*w+1375535)*y+(((684030)*w+386512)*j+((360975)*w-1841418)*w-182532)*j+((-10812299)*w+4420372)*w-498680)*y+((((646859)*w+12546)*w-85000)*j+((221013)*w-130127)*w+60000)*j+((84751)*w-105798)*w+55000)*y+((((56399)*w)*w)*j+((-10854)*w)*w)*j+((125)*w)*w)*y)/10000

def d3 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((((-1472634)*y+(1025240)*j+(7567420)*w-362448)*y+((-95069)*j+(2827336)*w-125135)*j+((17254132)*w-5120079)*w+148079)*y+(((-104923)*w)*j+((-668975)*w+92364)*w)*j+((-130954)*w+25213)*w)*y+((((-80800)*w)*w)*j+((15916)*w)*w)*j+((-284)*w)*w)*y)/10000

def d4 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((((926128)*y+(-306128)*j+(-2917596)*w+136933)*y+((-7642)*j+(-1064102)*w+5872)*j+((-8451354)*w+2328648)*w+1139)*y+(((47823)*w)*j+((323282)*w-42509)*w)*j+((72403)*w-13911)*w)*y+((((39023)*w)*w)*j+((-8026)*w)*w)*j+((172)*w)*w)*y)/10000

def price (x : Expr) : Expr :=
  ((((d4)*x+d3)*x+d2)*x+d1)*x+d0

def average : Expr :=
  d0/1+d1/2+d2/3+d3/4+d4/5

def margin (x y j w g a : Expr) : Expr :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let p := 2-s
  let A := n*w
  let D := y*A
  let B0 := A+2*y*U
  let K := 2*n-s*(2*n*(1+2*j)/3+s*g)
  let Z₀ := s*(p-s*K)
  let R := u^2-j*Z₀
  let m := (1-D)*R
  let h := 1-m
  let M := 1+j*R
  let N := 1+(j-D)*R
  let J := (y-s)*(u-j*(y-s)*(a)/4)
  let e := J*(1-B0)
  let r := u^2-e
  let l := u^2*B0+j*e
  let P := r+(u^2-n*J)*(2*B0-1)^2/8
  let L := 2*u-U
  let B := U*(1-2*n*s)
  let C := B-L
  let b := 2*u*y-s*U
  let v := 2*u*U*s*(2*y-s)+D*U-b
  let E := s*v*(2*r-l)
  let H := U-B*m+2*s*u^2*U*(4*y-3*s)+D*U+s*b
  let F := j*(1-j)*N*(C*R*l+E)^2+M*(C*(j-D)*R*l+j*E)^2
  let hr := (-8*s*(D*u^2+n*(1-D)*Z₀)*U^2+4*s*n*m*U^2+
        4*s^2*D*u^2*U^2-2*s*b*U+U^2*h+4*s*v^2)
  let cr := (-4*s*(1-D)*((3+j)*u^2-n*(1+n)*Z₀)*U^2+
        4*s^2*(1-D)*u^2*U^2+2*s*v*U+U^2*(1-D*u^2-(1-D)*Z₀))
  let base := L^2+u^2*U^2*(1-8*s+4*s^2)-2*s*b*U
  let tax := U^2*(1-j)*D*P*s*(2+s+s^2)*(2+y*w)
  let small := (l*(2*L*B-L^2)*m+2*L*E+r*hr+l*cr+e*base+tax)
  let num := (M*N*l*(r*H^2+h*small)+h*F)
  let den := 2*u^6*h*M*N*l
  den*(price x)-U^2*num

def budget (x y j w : Expr) : Expr :=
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
  let fee := 2*y*B*U^2*(y/4+2*w/5)
  2*p^2*h*(4*y*B*U^2-bill-fee-(average))+U*(y*p^2*a^2+B*h*c)

end CoreFlame

end
end Landau.Sharp.Digits.Vector
