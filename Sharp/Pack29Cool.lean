module
public import Sharp.Pack29Rectangle
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreCool
open Expr

def d0 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((-15111156)*y+(-3958006)*j+(-18788968)*w+30465352)*y+((-1121617)*j+(-7099990)*w+7751174)*j+((1892655)*w+24554813)*w-21506560)*y+(((-1080761)*w+1311358)*j+((-226915)*w+6711663)*w-5016128)*j+((107007)*w-17822544)*w+5309176)*y+((((616374)*w+289315)*w-322177)*j+((-810992)*w-1033385)*w+1008042)*j+((474903)*w+5945022)*w-73194)/1800000

def d1 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((-33436388)*y+(-9405133)*j+(19448311)*w+24484273)*y+((689194)*j+(9036656)*w+6041910)*j+((-17482226)*w-6642109)*w-402030)*y+(((-562017)*w-249773)*j+((152066)*w-3960324)*w-16682)*j+((8822219)*w-7248050)*w+164126)/1800000

def d2 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((48096525)*y+(12997628)*j+(-31918579)*w+2453556)*y+((-241374)*j+(-9615247)*w-9114177)*j+((13943565)*w+61142417)*w-30586528)*y+(((1308826)*w-285267)*j+((-89243)*w+1951804)*w+905991)*j+((-10017098)*w-12327805)*w+7461197)/1800000

def d3 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((-104972347)*y+(-1983023)*j+(-77560499)*w+70091114)*y+((106178)*j+(3883235)*w+1856702)*j+((5217299)*w+25978013)*w-11870586)/1800000

def d4 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((65137361)*y+(2939954)*j+(59142300)*w-1978901)*y+((-24662)*j+(-3000037)*w-3463255)*j+((-2085093)*w-10418785)*w-6742855)/1800000

def d5 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((-63469284)*y+(2303295)*j+(-15769534)*w+22017241)/1800000

def d6 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((28759022)*y+(-801422)*j+(8054669)*w-9939572)/1800000

def price (x : Expr) : Expr :=
  ((((((d6)*x+d5)*x+d4)*x+d3)*x+d2)*x+d1)*x+d0

def average : Expr :=
  d0/1+d1/2+d2/3+d3/4+d4/5+d5/6+d6/7

def margin (x y j w g a : Expr) : Expr :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let p := 2-s
  let D := w
  let B0 := (5+12*y+6*j+25*D)/20
  let C0 := 4*D
  let C1 := 6*y+j-7*D
  let K := 2*n-s*(2*n*(1+2*j)/3+s*(g-j*j/2+s/16))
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
  let P := r
  let L := 2*u-U
  let B := U*(1-2*n*s)
  let C := B-L
  let b := 2*u*y-s*U
  let v := u*s*B0+2*u*U*(y-s)*(C0+s*C1)-b
  let E := s*v*(2*r-l)
  let H := U-B*m+2*u^2*(s*B0+U*((y-2*s)*C0+s*(2*y-3*s)*C1))+s*b
  let F := j*(1-j)*N*(C*R*l+E)^2+M*(C*(j-D)*R*l+j*E)^2
  let hr := (-8*s*(D*u^2+n*(1-D)*Z₀)*U^2+4*s*n*m*U^2+
        4*s^2*D*u^2*U^2-2*s*b*U+U^2*h+4*s*v^2)
  let cr := (-4*s*(1-D)*((3+j)*u^2-n*(1+n)*Z₀)*U^2+
        4*s^2*(1-D)*u^2*U^2+2*s*v*U+U^2*(1-D*u^2-(1-D)*Z₀))
  let base := L^2+u^2*U^2*(1-8*s+4*s^2)-2*s*b*U
  let tax := U^2*(1-j)*D*P*s*(2-s)*(2*n+D)
  let small := (l*(2*L*B-L^2)*m+2*L*E+r*hr+l*cr+e*base)
  let num := (M*N*l*(n*r*H^2+h*(n*small+tax))+h*F*n)
  let den := 2*n*u^6*h*M*N*l
  den*(price x)-U^2*num

def budget (x y j w : Expr) : Expr :=
  let n := 1+j
  let p := 2-y
  let U := 1-y
  let D := w
  let B := (5+12*y+6*j+25*D)/20
  let K := 2*n-y*(2*n*(1+2*j)/3+y*(x-j*j/2+y/16))
  let R := p-y*K
  let h := y*K+D*R
  let Y₀ := 2*U^2-y
  let a := 2*U^2*D+2*y*n*(1-D)*R-y*B
  let c := (1-D)*Y₀*(4*(U^2-n*y*R)*p-Y₀*R)
  2*p^2*h*(39*y*B*U^2/10-(average))+U*(p^2*a^2+B*h*c)

end CoreCool

end
end Landau.Sharp.Digits.Vector
